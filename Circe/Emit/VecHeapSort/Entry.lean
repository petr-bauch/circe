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
/- Part: entry + forward mirrors + sift twins (split from `Circe.Emit.VecHeapSort`, line budget;
`Circe.Emit.VecHeapSort` re-exports this part). -/
import Circe.Emit.VecListRev
import Circe.Emit.VecSelectionSort
import Circe.Lemmas.CheckedIx
import Circe.Eval.Stmt

/-! ## H: `heap_sort` entry -/

/-- Mangled name of the heapsort entry. -/
def heapName : String :=
  "_Z9heap_sortRSt6vectorIiSaIiEEm"

/-- Seed: `i = last = B = n`; the remaining cursors start at
    zero (never read before their first bind, and `envUpdate`
    needs every assigned slot present). Matches `mkHeapEnv`. -/
def heapSeed : CStmt :=
  .seq (.let_ "i" (.u 64) (.var "n"))
  (.seq (.let_ "last" (.u 64) (.var "n"))
  (.seq (.let_ "B" (.u 64) (.var "n"))
  (.seq (.let_ "root" (.u 64) (.lit (.u64 0)))
  (.seq (.let_ "child" (.u 64) (.lit (.u64 0)))
  (.seq (.let_ "other" (.u 64) (.lit (.u64 0)))
  (.seq (.let_ "aR" (.i 32) (.lit (.i32 0)))
    (.let_ "aC" (.i 32) (.lit (.i32 0)))))))))

/-- Child indices: `child = 2*root+1`, `other = child+1`
    (wrapping `u64`). -/
def siftIdx : CStmt :=
  .seq (.assign "child"
    (.uadd (.umul (.var "root") (.lit (.u64 2))) (.lit (.u64 1))))
  (.assign "other" (.uadd (.var "child") (.lit (.u64 1))))

/-- Child pick: `if other < B and v[other] > v[child]`, take
    `other` (nested `if_`, the `&&` shape — the `at()` reads
    run only under the bound guard). -/
def siftPick : CStmt :=
  .if_ (.ult (.var "other") (.var "B"))
    (.if_ (.slt (.stdVecAt "v" (.var "child"))
              (.stdVecAt "v" (.var "other")))
      (.assign "child" (.var "other"))
      .skip)
    .skip

/-- Compare binds + swap-or-break: read both words (miss is
    loud), swap through `vecSet` and advance on `aR < aC`,
    `break` otherwise. -/
def siftSwap : CStmt :=
  .seq (.assign "aR" (.stdVecAt "v" (.var "root")))
  (.seq (.assign "aC" (.stdVecAt "v" (.var "child")))
  (.if_ (.slt (.var "aR") (.var "aC"))
    (.seq (.vecSet "v" (.var "root") (.var "aC"))
      (.seq (.vecSet "v" (.var "child") (.var "aR"))
        (.assign "root" (.var "child"))))
    .break_))

/-- One sift iteration: indices, bound-break exit, pick,
    compare binds, swap-or-break (fall-through re-sifts). -/
def heapSiftBody : CStmt :=
  .seq siftIdx
  (.if_ (.ult (.var "child") (.var "B"))
    (.seq siftPick siftSwap)
    .break_)

/-- The sift: `while (true)` with break exits. -/
def heapSift : CStmt :=
  .while_ (.lit (.b true)) heapSiftBody

/-- Heapify drain body: `i--`, sift from `i`. -/
def heapDrainBody : CStmt :=
  .seq (.assign "i" (.usub (.var "i") (.lit (.u64 1))))
  (.seq (.assign "root" (.var "i"))
    heapSift)

/-- Heapify drain: `while (i != 0)`. -/
def heapDrain : CStmt :=
  .while_ (.une (.var "i") (.lit (.u64 0))) heapDrainBody

/-- Extract swap: exchange root/last words, shrink the sift
    bound to the new `last`. -/
def extrSwap : CStmt :=
  .seq (.assign "aR" (.stdVecAt "v" (.lit (.u64 0))))
  (.seq (.assign "aC" (.stdVecAt "v" (.var "last")))
  (.seq (.vecSet "v" (.lit (.u64 0)) (.var "aC"))
  (.seq (.vecSet "v" (.var "last") (.var "aR"))
    (.assign "B" (.var "last")))))

/-- Extract drain body: `last--`, swap, sift from the root. -/
def extrDrainBody : CStmt :=
  .seq (.assign "last" (.usub (.var "last") (.lit (.u64 1))))
  (.seq extrSwap
  (.seq (.assign "root" (.lit (.u64 0)))
    heapSift))

/-- Extract drain: `while (last != 0)`. -/
def extrDrain : CStmt :=
  .while_ (.une (.var "last") (.lit (.u64 0))) extrDrainBody

/-- Canonical CoreIR for `heap_sort`: seed, heapify, extract,
    return of the updated words (C++ `void` functionalizes as
    words threading, the R precedent). -/
def heapSortFunc : Func :=
  ⟨heapName,
   [{ name := "v", ty := stdVecObjTy, role := .mutBorrow 0 },
    { name := "n", ty := .u 64, role := .owned }],
   stdVecObjTy,
   (.seq heapSeed
     (.seq heapDrain
       (.seq extrDrain
         (.return_ (.var "v")))))⟩

/-- Whole-program wrapper: the single-function `heapSortFunc`
    program (no calls; the singleton list suffices for
    `evalProgFunc` composition in the differential test). -/
def heapSortProg : Prog := [heapSortFunc]

/-- Sift environment: reified words, heap length, down-counters,
    sift bound, cursors, compare binds. Built as an `envExtend`
    chain in seed order, so the seed lets land on it exactly. -/
def mkHeapEnv (vL : List (BitVec 32))
    (n i last B root child other : BitVec 64)
    (aR aC : BitVec 32) : Env :=
  envExtend (envExtend (envExtend (envExtend (envExtend (envExtend
    (envExtend (envExtend [("v", .stdVecVal vL), ("n", .u64 n)]
      "i" (.u64 i)) "last" (.u64 last)) "B" (.u64 B))
      "root" (.u64 root)) "child" (.u64 child))
      "other" (.u64 other)) "aR" (.i32 aR)) "aC" (.i32 aC)

theorem mkHeapEnv_v (vL : List (BitVec 32))
    (n i last B root child other : BitVec 64)
    (aR aC : BitVec 32) :
    envLookup (mkHeapEnv vL n i last B root child other aR aC) "v" =
      some (.stdVecVal vL) := by
  simp [mkHeapEnv, envExtend, envLookup]

theorem mkHeapEnv_n (vL : List (BitVec 32))
    (n i last B root child other : BitVec 64)
    (aR aC : BitVec 32) :
    envLookup (mkHeapEnv vL n i last B root child other aR aC) "n" =
      some (.u64 n) := by
  simp [mkHeapEnv, envExtend, envLookup]

theorem mkHeapEnv_i (vL : List (BitVec 32))
    (n i last B root child other : BitVec 64)
    (aR aC : BitVec 32) :
    envLookup (mkHeapEnv vL n i last B root child other aR aC) "i" =
      some (.u64 i) := by
  simp [mkHeapEnv, envExtend, envLookup]

theorem mkHeapEnv_last (vL : List (BitVec 32))
    (n i last B root child other : BitVec 64)
    (aR aC : BitVec 32) :
    envLookup (mkHeapEnv vL n i last B root child other aR aC) "last" =
      some (.u64 last) := by
  simp [mkHeapEnv, envExtend, envLookup]

theorem mkHeapEnv_B (vL : List (BitVec 32))
    (n i last B root child other : BitVec 64)
    (aR aC : BitVec 32) :
    envLookup (mkHeapEnv vL n i last B root child other aR aC) "B" =
      some (.u64 B) := by
  simp [mkHeapEnv, envExtend, envLookup]

theorem mkHeapEnv_root (vL : List (BitVec 32))
    (n i last B root child other : BitVec 64)
    (aR aC : BitVec 32) :
    envLookup (mkHeapEnv vL n i last B root child other aR aC) "root" =
      some (.u64 root) := by
  simp [mkHeapEnv, envExtend, envLookup]

theorem mkHeapEnv_child (vL : List (BitVec 32))
    (n i last B root child other : BitVec 64)
    (aR aC : BitVec 32) :
    envLookup (mkHeapEnv vL n i last B root child other aR aC) "child" =
      some (.u64 child) := by
  simp [mkHeapEnv, envExtend, envLookup]

theorem mkHeapEnv_other (vL : List (BitVec 32))
    (n i last B root child other : BitVec 64)
    (aR aC : BitVec 32) :
    envLookup (mkHeapEnv vL n i last B root child other aR aC) "other" =
      some (.u64 other) := by
  simp [mkHeapEnv, envExtend, envLookup]

theorem mkHeapEnv_aR (vL : List (BitVec 32))
    (n i last B root child other : BitVec 64)
    (aR aC : BitVec 32) :
    envLookup (mkHeapEnv vL n i last B root child other aR aC) "aR" =
      some (.i32 aR) := by
  simp [mkHeapEnv, envExtend, envLookup]

theorem mkHeapEnv_aC (vL : List (BitVec 32))
    (n i last B root child other : BitVec 64)
    (aR aC : BitVec 32) :
    envLookup (mkHeapEnv vL n i last B root child other aR aC) "aC" =
      some (.i32 aC) := by
  simp [mkHeapEnv, envExtend, envLookup]

/-! ## Forward mirrors (fuel-threaded) -/

/-- One sift level: bound-break exit, child pick (read-guarded),
    compare + swap-recurse (each `at()` site gets its own match,
    evaluator fidelity — reads and ptr-stores at the same index
    coincide since nothing mutates between them). -/
def siftFwd (F : Nat) (v : List (BitVec 32))
    (bound root : BitVec 64) : Result (List (BitVec 32)) :=
  match F with
  | 0 => .error .AssertFail
  | F + 1 =>
    let child := root * 2 + 1
    if child.ult bound then
      let other := child + 1
      if other.ult bound then
        match v[other.toNat]?, v[child.toNat]? with
        | some wo, some wc =>
          let cand := if wc.slt wo then other else child
          match v[root.toNat]?, v[cand.toNat]? with
          | some a, some b =>
            if a.slt b then
              siftFwd F (v.set root.toNat b |>.set cand.toNat a)
                bound cand
            else .ok v
          | _, _ => .error .OOB
        | _, _ => .error .OOB
      else
        match v[root.toNat]?, v[child.toNat]? with
        | some a, some b =>
          if a.slt b then
            siftFwd F (v.set root.toNat b |>.set child.toNat a)
              bound child
          else .ok v
        | _, _ => .error .OOB
    else .ok v

/-- Heapify drain: count `i` down, sifting from each. -/
def heapifyFwd (F : Nat) (v : List (BitVec 32))
    (n i : BitVec 64) : Result (List (BitVec 32)) :=
  match F with
  | 0 => if i != 0 then .error .AssertFail else .ok v
  | F + 1 =>
    if i != 0 then
      let i' := i - 1
      match siftFwd F v n i' with
      | .error e => .error e
      | .ok v' => heapifyFwd F v' n i'
    else .ok v

/-- Extract drain: count `last` down, swapping root/last and
    re-sifting the shrunk heap. -/
def extractFwd (F : Nat) (v : List (BitVec 32))
    (n last : BitVec 64) : Result (List (BitVec 32)) :=
  match F with
  | 0 => if last != 0 then .error .AssertFail else .ok v
  | F + 1 =>
    if last != 0 then
      let last' := last - 1
      match v[0]?, v[last'.toNat]? with
      | some a, some b =>
        match siftFwd F (v.set 0 b |>.set last'.toNat a) last' 0 with
        | .error e => .error e
        | .ok v' => extractFwd F v' n last'
      | _, _ => .error .OOB
    else .ok v

/-- Entry mirror: heapify, then extract; the words out. -/
def heapSortFwd (F : Nat) (v : List (BitVec 32))
    (n : BitVec 64) : Result Value :=
  match heapifyFwd F v n n with
  | .error e => .error e
  | .ok v' =>
    match extractFwd F v' n n with
    | .error e => .error e
    | .ok v'' => .ok (.stdVecVal v'')

/-! ## Sift fragment twins (straight-line, J2-shaped) -/

/-- Index computation: `child = root*2+1`, `other = child+1`
    (any fuel). -/
theorem siftIdx_ok (F : Nat) (vL : List (BitVec 32))
    (n i last B root child other : BitVec 64) (aR aC : BitVec 32) :
    evalStmtFuel F siftIdx
      (mkHeapEnv vL n i last B root child other aR aC) =
      .ok (mkHeapEnv vL n i last B root (root*2+1) (root*2+1+1) aR aC,
        .fellThrough) := by
  have hbody : siftIdx =
      (.seq (.assign "child"
        (.uadd (.umul (.var "root") (.lit (.u64 2))) (.lit (.u64 1))))
      (.assign "other"
        (.uadd (.var "child") (.lit (.u64 1))))) := rfl
  have hroot : evalExpr (.var "root")
      (mkHeapEnv vL n i last B root child other aR aC) =
      .ok (.u64 root) :=
    evalExpr_var_hit _ _ _ (mkHeapEnv_root _ _ _ _ _ _ _ _ _ _)
  have h2 : evalExpr (.lit (.u64 2))
      (mkHeapEnv vL n i last B root child other aR aC) =
      .ok (.u64 2) := rfl
  have h1 : evalExpr (.lit (.u64 1))
      (mkHeapEnv vL n i last B root child other aR aC) =
      .ok (.u64 1) := rfl
  have hmul := evalExpr_umul_u64 _ _ _ _ _ hroot h2
  have hchildE := evalExpr_uadd_u64 _ _ _ _ _ hmul h1
  have hchild : evalExpr
      (.uadd (.umul (.var "root") (.lit (.u64 2))) (.lit (.u64 1)))
      (mkHeapEnv vL n i last B root child other aR aC) =
      .ok (.u64 (root*2+1)) := hchildE
  have huC : envUpdate
      (mkHeapEnv vL n i last B root child other aR aC) "child"
      (.u64 (root*2+1)) =
      some (mkHeapEnv vL n i last B root (root*2+1) other aR aC) := by
    simp [mkHeapEnv, envExtend, envUpdate]
  have hassignC := evalStmtFuel_assign F "child"
    (.uadd (.umul (.var "root") (.lit (.u64 2))) (.lit (.u64 1)))
    (mkHeapEnv vL n i last B root child other aR aC) _ _ hchild huC
  have hchild2 : evalExpr (.var "child")
      (mkHeapEnv vL n i last B root (root*2+1) other aR aC) =
      .ok (.u64 (root*2+1)) :=
    evalExpr_var_hit _ _ _
      (mkHeapEnv_child _ _ _ _ _ _ _ _ _ _)
  have h1' : evalExpr (.lit (.u64 1))
      (mkHeapEnv vL n i last B root (root*2+1) other aR aC) =
      .ok (.u64 1) := rfl
  have hotherE := evalExpr_uadd_u64 _ _ _ _ _ hchild2 h1'
  have hother : evalExpr (.uadd (.var "child") (.lit (.u64 1)))
      (mkHeapEnv vL n i last B root (root*2+1) other aR aC) =
      .ok (.u64 (root*2+1+1)) := hotherE
  have huO : envUpdate
      (mkHeapEnv vL n i last B root (root*2+1) other aR aC) "other"
      (.u64 (root*2+1+1)) =
      some (mkHeapEnv vL n i last B root (root*2+1) (root*2+1+1)
        aR aC) := by
    simp [mkHeapEnv, envExtend, envUpdate]
  have hassignO := evalStmtFuel_assign F "other"
    (.uadd (.var "child") (.lit (.u64 1)))
    (mkHeapEnv vL n i last B root (root*2+1) other aR aC) _ _
    hother huO
  have hidx : evalStmtFuel F
      (.seq (.assign "child"
        (.uadd (.umul (.var "root") (.lit (.u64 2))) (.lit (.u64 1))))
      (.assign "other" (.uadd (.var "child") (.lit (.u64 1)))))
      (mkHeapEnv vL n i last B root child other aR aC) =
      evalStmtFuel F
      (.assign "other" (.uadd (.var "child") (.lit (.u64 1))))
      (mkHeapEnv vL n i last B root (root*2+1) other aR aC) :=
    evalStmtFuel_seq_fallthrough F _ _ _ _ hassignC
  rw [hbody]
  exact hidx.trans hassignO

/-- Pick taken: `other < B` with the larger word at `other`. -/
theorem siftPick_take (F : Nat) (vL : List (BitVec 32))
    (n i last B root child other : BitVec 64) (aR aC : BitVec 32)
    (wo wc : BitVec 32)
    (ho : other.ult B = true)
    (hgo : vL[other.toNat]? = some wo)
    (hgc : vL[child.toNat]? = some wc)
    (hlt : wc.slt wo = true) :
    evalStmtFuel F siftPick
      (mkHeapEnv vL n i last B root child other aR aC) =
      .ok (mkHeapEnv vL n i last B root other other aR aC,
        .fellThrough) := by
  have hbody : siftPick =
      (.if_ (.ult (.var "other") (.var "B"))
        (.if_ (.slt (.stdVecAt "v" (.var "child"))
                    (.stdVecAt "v" (.var "other")))
          (.assign "child" (.var "other"))
          .skip)
        .skip) := rfl
  have hother : evalExpr (.var "other")
      (mkHeapEnv vL n i last B root child other aR aC) =
      .ok (.u64 other) :=
    evalExpr_var_hit _ _ _ (mkHeapEnv_other _ _ _ _ _ _ _ _ _ _)
  have hB : evalExpr (.var "B")
      (mkHeapEnv vL n i last B root child other aR aC) =
      .ok (.u64 B) :=
    evalExpr_var_hit _ _ _ (mkHeapEnv_B _ _ _ _ _ _ _ _ _ _)
  have hcond := evalExpr_ult_u64 _ _ _ _ _ hother hB
  rw [ho] at hcond
  have hv : envLookup
      (mkHeapEnv vL n i last B root child other aR aC) "v" =
      some (.stdVecVal vL) :=
    mkHeapEnv_v _ _ _ _ _ _ _ _ _ _
  have hchild : evalExpr (.var "child")
      (mkHeapEnv vL n i last B root child other aR aC) =
      .ok (.u64 child) :=
    evalExpr_var_hit _ _ _ (mkHeapEnv_child _ _ _ _ _ _ _ _ _ _)
  have hro : evalExpr (.stdVecAt "v" (.var "other"))
      (mkHeapEnv vL n i last B root child other aR aC) =
      .ok (.i32 wo) :=
    evalExpr_stdVecAt_some _ _ _ _ _ _ hv hother hgo
  have hrc : evalExpr (.stdVecAt "v" (.var "child"))
      (mkHeapEnv vL n i last B root child other aR aC) =
      .ok (.i32 wc) :=
    evalExpr_stdVecAt_some _ _ _ _ _ _ hv hchild hgc
  have hcond2 := evalExpr_slt_i32 _ _ _ _ _ hrc hro
  rw [hlt] at hcond2
  have htake : evalExpr (.var "other")
      (mkHeapEnv vL n i last B root child other aR aC) =
      .ok (.u64 other) := hother
  have hu : envUpdate
      (mkHeapEnv vL n i last B root child other aR aC) "child"
      (.u64 other) =
      some (mkHeapEnv vL n i last B root other other aR aC) := by
    simp [mkHeapEnv, envExtend, envUpdate]
  have hassign := evalStmtFuel_assign F "child" (.var "other")
    (mkHeapEnv vL n i last B root child other aR aC) _ _ htake hu
  rw [hbody]
  exact ((evalStmtFuel_if_true F _ _ _ _ hcond).trans
    ((evalStmtFuel_if_true F _ _ _ _ hcond2).trans hassign))

/-- Pick skipped: `other` out of the heap. -/
theorem siftPick_skipO (F : Nat) (vL : List (BitVec 32))
    (n i last B root child other : BitVec 64) (aR aC : BitVec 32)
    (ho : other.ult B = false) :
    evalStmtFuel F siftPick
      (mkHeapEnv vL n i last B root child other aR aC) =
      .ok (mkHeapEnv vL n i last B root child other aR aC,
        .fellThrough) := by
  have hother : evalExpr (.var "other")
      (mkHeapEnv vL n i last B root child other aR aC) =
      .ok (.u64 other) :=
    evalExpr_var_hit _ _ _ (mkHeapEnv_other _ _ _ _ _ _ _ _ _ _)
  have hB : evalExpr (.var "B")
      (mkHeapEnv vL n i last B root child other aR aC) =
      .ok (.u64 B) :=
    evalExpr_var_hit _ _ _ (mkHeapEnv_B _ _ _ _ _ _ _ _ _ _)
  have hcond := evalExpr_ult_u64 _ _ _ _ _ hother hB
  rw [ho] at hcond
  have hbody : siftPick =
      (.if_ (.ult (.var "other") (.var "B"))
        (.if_ (.slt (.stdVecAt "v" (.var "child"))
                    (.stdVecAt "v" (.var "other")))
          (.assign "child" (.var "other"))
          .skip)
        .skip) := rfl
  rw [hbody]
  exact (evalStmtFuel_if_false F _ _ _ _ hcond).trans
    (by cases F <;> simp [evalStmtFuel, evalStmtZero, evalStmtWith])

/-- Pick skipped: `child` already holds the larger word. -/
theorem siftPick_skipC (F : Nat) (vL : List (BitVec 32))
    (n i last B root child other : BitVec 64) (aR aC : BitVec 32)
    (wo wc : BitVec 32)
    (ho : other.ult B = true)
    (hgo : vL[other.toNat]? = some wo)
    (hgc : vL[child.toNat]? = some wc)
    (hlt : wc.slt wo = false) :
    evalStmtFuel F siftPick
      (mkHeapEnv vL n i last B root child other aR aC) =
      .ok (mkHeapEnv vL n i last B root child other aR aC,
        .fellThrough) := by
  have hother : evalExpr (.var "other")
      (mkHeapEnv vL n i last B root child other aR aC) =
      .ok (.u64 other) :=
    evalExpr_var_hit _ _ _ (mkHeapEnv_other _ _ _ _ _ _ _ _ _ _)
  have hB : evalExpr (.var "B")
      (mkHeapEnv vL n i last B root child other aR aC) =
      .ok (.u64 B) :=
    evalExpr_var_hit _ _ _ (mkHeapEnv_B _ _ _ _ _ _ _ _ _ _)
  have hcond := evalExpr_ult_u64 _ _ _ _ _ hother hB
  rw [ho] at hcond
  have hv : envLookup
      (mkHeapEnv vL n i last B root child other aR aC) "v" =
      some (.stdVecVal vL) :=
    mkHeapEnv_v _ _ _ _ _ _ _ _ _ _
  have hchild : evalExpr (.var "child")
      (mkHeapEnv vL n i last B root child other aR aC) =
      .ok (.u64 child) :=
    evalExpr_var_hit _ _ _ (mkHeapEnv_child _ _ _ _ _ _ _ _ _ _)
  have hro : evalExpr (.stdVecAt "v" (.var "other"))
      (mkHeapEnv vL n i last B root child other aR aC) =
      .ok (.i32 wo) :=
    evalExpr_stdVecAt_some _ _ _ _ _ _ hv hother hgo
  have hrc : evalExpr (.stdVecAt "v" (.var "child"))
      (mkHeapEnv vL n i last B root child other aR aC) =
      .ok (.i32 wc) :=
    evalExpr_stdVecAt_some _ _ _ _ _ _ hv hchild hgc
  have hcond2 := evalExpr_slt_i32 _ _ _ _ _ hrc hro
  rw [hlt] at hcond2
  have hbody : siftPick =
      (.if_ (.ult (.var "other") (.var "B"))
        (.if_ (.slt (.stdVecAt "v" (.var "child"))
                    (.stdVecAt "v" (.var "other")))
          (.assign "child" (.var "other"))
          .skip)
        .skip) := rfl
  rw [hbody]
  exact ((evalStmtFuel_if_true F _ _ _ _ hcond).trans
    ((evalStmtFuel_if_false F _ _ _ _ hcond2).trans
      (by cases F <;> simp [evalStmtFuel, evalStmtZero, evalStmtWith])))

/-- Pick misses on `other` (read order: `child` first). -/
theorem siftPick_errO (F : Nat) (vL : List (BitVec 32))
    (n i last B root child other : BitVec 64) (aR aC : BitVec 32)
    (wc : BitVec 32)
    (ho : other.ult B = true)
    (hgc : vL[child.toNat]? = some wc)
    (hgo : vL[other.toNat]? = none) :
    evalStmtFuel F siftPick
      (mkHeapEnv vL n i last B root child other aR aC) =
      .error .OOB := by
  have hother : evalExpr (.var "other")
      (mkHeapEnv vL n i last B root child other aR aC) =
      .ok (.u64 other) :=
    evalExpr_var_hit _ _ _ (mkHeapEnv_other _ _ _ _ _ _ _ _ _ _)
  have hB : evalExpr (.var "B")
      (mkHeapEnv vL n i last B root child other aR aC) =
      .ok (.u64 B) :=
    evalExpr_var_hit _ _ _ (mkHeapEnv_B _ _ _ _ _ _ _ _ _ _)
  have hcond := evalExpr_ult_u64 _ _ _ _ _ hother hB
  rw [ho] at hcond
  have hv : envLookup
      (mkHeapEnv vL n i last B root child other aR aC) "v" =
      some (.stdVecVal vL) :=
    mkHeapEnv_v _ _ _ _ _ _ _ _ _ _
  have hchild : evalExpr (.var "child")
      (mkHeapEnv vL n i last B root child other aR aC) =
      .ok (.u64 child) :=
    evalExpr_var_hit _ _ _ (mkHeapEnv_child _ _ _ _ _ _ _ _ _ _)
  have hrc : evalExpr (.stdVecAt "v" (.var "child"))
      (mkHeapEnv vL n i last B root child other aR aC) =
      .ok (.i32 wc) :=
    evalExpr_stdVecAt_some _ _ _ _ _ _ hv hchild hgc
  have hro : evalExpr (.stdVecAt "v" (.var "other"))
      (mkHeapEnv vL n i last B root child other aR aC) =
      .error .OOB :=
    evalExpr_stdVecAt_oob _ _ _ _ _ hv hother hgo
  have hunfold : evalExpr
      (.slt (.stdVecAt "v" (.var "child"))
            (.stdVecAt "v" (.var "other")))
      (mkHeapEnv vL n i last B root child other aR aC) =
      match evalExpr (.stdVecAt "v" (.var "child"))
              (mkHeapEnv vL n i last B root child other aR aC),
            evalExpr (.stdVecAt "v" (.var "other"))
              (mkHeapEnv vL n i last B root child other aR aC) with
      | .ok (.i32 x), .ok (.i32 y) => .ok (.b (x.slt y))
      | .ok _, .ok _ => .error .AssertFail
      | .error e, _ => .error e
      | _, .error e => .error e := rfl
  have herr : evalExpr
      (.slt (.stdVecAt "v" (.var "child"))
            (.stdVecAt "v" (.var "other")))
      (mkHeapEnv vL n i last B root child other aR aC) =
      .error .OOB := by
    rw [hunfold, hrc, hro]
  have hbody : siftPick =
      (.if_ (.ult (.var "other") (.var "B"))
        (.if_ (.slt (.stdVecAt "v" (.var "child"))
                    (.stdVecAt "v" (.var "other")))
          (.assign "child" (.var "other"))
          .skip)
        .skip) := rfl
  rw [hbody]
  exact (evalStmtFuel_if_true F _ _ _ _ hcond).trans
    (by cases F <;> simp only [evalStmtFuel, evalStmtZero, evalStmtWith, herr])

/-- Pick misses on `child` (evaluated first). -/
theorem siftPick_errC (F : Nat) (vL : List (BitVec 32))
    (n i last B root child other : BitVec 64) (aR aC : BitVec 32)
    (hgc : vL[child.toNat]? = none)
    (ho : other.ult B = true) :
    evalStmtFuel F siftPick
      (mkHeapEnv vL n i last B root child other aR aC) =
      .error .OOB := by
  have hother : evalExpr (.var "other")
      (mkHeapEnv vL n i last B root child other aR aC) =
      .ok (.u64 other) :=
    evalExpr_var_hit _ _ _ (mkHeapEnv_other _ _ _ _ _ _ _ _ _ _)
  have hB : evalExpr (.var "B")
      (mkHeapEnv vL n i last B root child other aR aC) =
      .ok (.u64 B) :=
    evalExpr_var_hit _ _ _ (mkHeapEnv_B _ _ _ _ _ _ _ _ _ _)
  have hcond := evalExpr_ult_u64 _ _ _ _ _ hother hB
  rw [ho] at hcond
  have hv : envLookup
      (mkHeapEnv vL n i last B root child other aR aC) "v" =
      some (.stdVecVal vL) :=
    mkHeapEnv_v _ _ _ _ _ _ _ _ _ _
  have hchild : evalExpr (.var "child")
      (mkHeapEnv vL n i last B root child other aR aC) =
      .ok (.u64 child) :=
    evalExpr_var_hit _ _ _ (mkHeapEnv_child _ _ _ _ _ _ _ _ _ _)
  have hrc : evalExpr (.stdVecAt "v" (.var "child"))
      (mkHeapEnv vL n i last B root child other aR aC) =
      .error .OOB :=
    evalExpr_stdVecAt_oob _ _ _ _ _ hv hchild hgc
  have hunfold : evalExpr
      (.slt (.stdVecAt "v" (.var "child"))
            (.stdVecAt "v" (.var "other")))
      (mkHeapEnv vL n i last B root child other aR aC) =
      match evalExpr (.stdVecAt "v" (.var "child"))
              (mkHeapEnv vL n i last B root child other aR aC),
            evalExpr (.stdVecAt "v" (.var "other"))
              (mkHeapEnv vL n i last B root child other aR aC) with
      | .ok (.i32 x), .ok (.i32 y) => .ok (.b (x.slt y))
      | .ok _, .ok _ => .error .AssertFail
      | .error e, _ => .error e
      | _, .error e => .error e := rfl
  have herr : evalExpr
      (.slt (.stdVecAt "v" (.var "child"))
            (.stdVecAt "v" (.var "other")))
      (mkHeapEnv vL n i last B root child other aR aC) =
      .error .OOB := by
    rw [hunfold, hrc]
  have hbody : siftPick =
      (.if_ (.ult (.var "other") (.var "B"))
        (.if_ (.slt (.stdVecAt "v" (.var "child"))
                    (.stdVecAt "v" (.var "other")))
          (.assign "child" (.var "other"))
          .skip)
        .skip) := rfl
  rw [hbody]
  exact (evalStmtFuel_if_true F _ _ _ _ hcond).trans
    (by cases F <;> simp only [evalStmtFuel, evalStmtZero, evalStmtWith, herr])

/-- Swap taken: `aR < aC` rewrites both links and advances. -/
theorem siftSwap_swap (F : Nat) (vL : List (BitVec 32))
    (n i last B root child other : BitVec 64) (aR aC : BitVec 32)
    (a b : BitVec 32)
    (hgr : vL[root.toNat]? = some a)
    (hgc : vL[child.toNat]? = some b)
    (hne : root.toNat ≠ child.toNat)
    (hlt : a.slt b = true) :
    evalStmtFuel F siftSwap
      (mkHeapEnv vL n i last B root child other aR aC) =
      .ok (mkHeapEnv ((vL.set root.toNat b).set child.toNat a)
        n i last B child child other a b, .fellThrough) := by
  have hbody : siftSwap =
      (.seq (.assign "aR" (.stdVecAt "v" (.var "root")))
      (.seq (.assign "aC" (.stdVecAt "v" (.var "child")))
      (.if_ (.slt (.var "aR") (.var "aC"))
        (.seq (.vecSet "v" (.var "root") (.var "aC"))
          (.seq (.vecSet "v" (.var "child") (.var "aR"))
            (.assign "root" (.var "child"))))
        .break_))) := rfl
  have hv : envLookup
      (mkHeapEnv vL n i last B root child other aR aC) "v" =
      some (.stdVecVal vL) :=
    mkHeapEnv_v _ _ _ _ _ _ _ _ _ _
  have hroot : evalExpr (.var "root")
      (mkHeapEnv vL n i last B root child other aR aC) =
      .ok (.u64 root) :=
    evalExpr_var_hit _ _ _ (mkHeapEnv_root _ _ _ _ _ _ _ _ _ _)
  have hchild : evalExpr (.var "child")
      (mkHeapEnv vL n i last B root child other aR aC) =
      .ok (.u64 child) :=
    evalExpr_var_hit _ _ _ (mkHeapEnv_child _ _ _ _ _ _ _ _ _ _)
  have hreadR := evalExpr_stdVecAt_some _ _ _ _ _ _ hv hroot hgr
  have huR : envUpdate
      (mkHeapEnv vL n i last B root child other aR aC) "aR"
      (.i32 a) =
      some (mkHeapEnv vL n i last B root child other a aC) := by
    simp [mkHeapEnv, envExtend, envUpdate]
  have hassignR := evalStmtFuel_assign F "aR"
    (.stdVecAt "v" (.var "root"))
    (mkHeapEnv vL n i last B root child other aR aC) _ _ hreadR huR
  have hchild2 : evalExpr (.var "child")
      (mkHeapEnv vL n i last B root child other a aC) =
      .ok (.u64 child) :=
    evalExpr_var_hit _ _ _
      (mkHeapEnv_child _ _ _ _ _ _ _ _ _ _)
  have hv2 : envLookup
      (mkHeapEnv vL n i last B root child other a aC) "v" =
      some (.stdVecVal vL) :=
    mkHeapEnv_v _ _ _ _ _ _ _ _ _ _
  have hreadC := evalExpr_stdVecAt_some _ _ _ _ _ _ hv2 hchild2 hgc
  have huC : envUpdate
      (mkHeapEnv vL n i last B root child other a aC) "aC"
      (.i32 b) =
      some (mkHeapEnv vL n i last B root child other a b) := by
    simp [mkHeapEnv, envExtend, envUpdate]
  have hassignC := evalStmtFuel_assign F "aC"
    (.stdVecAt "v" (.var "child"))
    (mkHeapEnv vL n i last B root child other a aC) _ _ hreadC huC
  have haR : evalExpr (.var "aR")
      (mkHeapEnv vL n i last B root child other a b) =
      .ok (.i32 a) :=
    evalExpr_var_hit _ _ _ (mkHeapEnv_aR _ _ _ _ _ _ _ _ _ _)
  have haC : evalExpr (.var "aC")
      (mkHeapEnv vL n i last B root child other a b) =
      .ok (.i32 b) :=
    evalExpr_var_hit _ _ _ (mkHeapEnv_aC _ _ _ _ _ _ _ _ _ _)
  have hcond := evalExpr_slt_i32 _ _ _ _ _ haR haC
  rw [hlt] at hcond
  have hroot2 : evalExpr (.var "root")
      (mkHeapEnv vL n i last B root child other a b) =
      .ok (.u64 root) :=
    evalExpr_var_hit _ _ _ (mkHeapEnv_root _ _ _ _ _ _ _ _ _ _)
  have hchild3 : evalExpr (.var "child")
      (mkHeapEnv vL n i last B root child other a b) =
      .ok (.u64 child) :=
    evalExpr_var_hit _ _ _ (mkHeapEnv_child _ _ _ _ _ _ _ _ _ _)
  have hv3 : envLookup
      (mkHeapEnv vL n i last B root child other a b) "v" =
      some (.stdVecVal vL) :=
    mkHeapEnv_v _ _ _ _ _ _ _ _ _ _
  have huR : envUpdate
      (mkHeapEnv vL n i last B root child other a b) "v"
      (.stdVecVal (vL.set root.toNat b)) =
      some (mkHeapEnv (vL.set root.toNat b) n i last B root child
        other a b) := by
    simp [mkHeapEnv, envExtend, envUpdate]
  have hsetR := evalStmtFuel_vecSet F "v" (.var "root") (.var "aC")
    (mkHeapEnv vL n i last B root child other a b)
    root b vL a _ hroot2 haC hv3 hgr huR
  have hroot3 : evalExpr (.var "root")
      (mkHeapEnv (vL.set root.toNat b) n i last B root child other
        a b) =
      .ok (.u64 root) :=
    evalExpr_var_hit _ _ _ (mkHeapEnv_root _ _ _ _ _ _ _ _ _ _)
  have hchild4 : evalExpr (.var "child")
      (mkHeapEnv (vL.set root.toNat b) n i last B root child other
        a b) =
      .ok (.u64 child) :=
    evalExpr_var_hit _ _ _ (mkHeapEnv_child _ _ _ _ _ _ _ _ _ _)
  have haR2 : evalExpr (.var "aR")
      (mkHeapEnv (vL.set root.toNat b) n i last B root child other
        a b) =
      .ok (.i32 a) :=
    evalExpr_var_hit _ _ _ (mkHeapEnv_aR _ _ _ _ _ _ _ _ _ _)
  have hv4 : envLookup
      (mkHeapEnv (vL.set root.toNat b) n i last B root child other
        a b) "v" =
      some (.stdVecVal (vL.set root.toNat b)) :=
    mkHeapEnv_v _ _ _ _ _ _ _ _ _ _
  have hget2 : ((vL.set root.toNat b)[child.toNat]? = some b) := by
    simp [hne, hgc]
  have huC : envUpdate
      (mkHeapEnv (vL.set root.toNat b) n i last B root child other
        a b) "v"
      (.stdVecVal ((vL.set root.toNat b).set child.toNat a)) =
      some (mkHeapEnv ((vL.set root.toNat b).set child.toNat a) n i
        last B root child other a b) := by
    simp [mkHeapEnv, envExtend, envUpdate]
  have hsetC := evalStmtFuel_vecSet F "v" (.var "child") (.var "aR")
    (mkHeapEnv (vL.set root.toNat b) n i last B root child other
      a b)
    child a (vL.set root.toNat b) b _ hchild4 haR2 hv4 hget2 huC
  have hchild5 : evalExpr (.var "child")
      (mkHeapEnv ((vL.set root.toNat b).set child.toNat a) n i last
        B root child other a b) =
      .ok (.u64 child) :=
    evalExpr_var_hit _ _ _ (mkHeapEnv_child _ _ _ _ _ _ _ _ _ _)
  have huRt : envUpdate
      (mkHeapEnv ((vL.set root.toNat b).set child.toNat a) n i last
        B root child other a b) "root" (.u64 child) =
      some (mkHeapEnv ((vL.set root.toNat b).set child.toNat a) n
        i last B child child other a b) := by
    simp [mkHeapEnv, envExtend, envUpdate]
  have hassignRt := evalStmtFuel_assign F "root" (.var "child")
    (mkHeapEnv ((vL.set root.toNat b).set child.toNat a) n i last
      B root child other a b) _ _ hchild5 huRt
  rw [hbody]
  exact (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hassignR
    (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hassignC
      ((evalStmtFuel_if_true F _ _ _ _ hcond).trans
        ((evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hsetR
          (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hsetC
            hassignRt))))))

/-- Swap skipped: heap order already holds (`broke`, binds kept). -/
theorem siftSwap_break (F : Nat) (vL : List (BitVec 32))
    (n i last B root child other : BitVec 64) (aR aC : BitVec 32)
    (a b : BitVec 32)
    (hgr : vL[root.toNat]? = some a)
    (hgc : vL[child.toNat]? = some b)
    (hlt : a.slt b = false) :
    evalStmtFuel F siftSwap
      (mkHeapEnv vL n i last B root child other aR aC) =
      .ok (mkHeapEnv vL n i last B root child other a b,
        .broke) := by
  have hbody : siftSwap =
      (.seq (.assign "aR" (.stdVecAt "v" (.var "root")))
      (.seq (.assign "aC" (.stdVecAt "v" (.var "child")))
      (.if_ (.slt (.var "aR") (.var "aC"))
        (.seq (.vecSet "v" (.var "root") (.var "aC"))
          (.seq (.vecSet "v" (.var "child") (.var "aR"))
            (.assign "root" (.var "child"))))
        .break_))) := rfl
  have hv : envLookup
      (mkHeapEnv vL n i last B root child other aR aC) "v" =
      some (.stdVecVal vL) :=
    mkHeapEnv_v _ _ _ _ _ _ _ _ _ _
  have hroot : evalExpr (.var "root")
      (mkHeapEnv vL n i last B root child other aR aC) =
      .ok (.u64 root) :=
    evalExpr_var_hit _ _ _ (mkHeapEnv_root _ _ _ _ _ _ _ _ _ _)
  have hchild : evalExpr (.var "child")
      (mkHeapEnv vL n i last B root child other aR aC) =
      .ok (.u64 child) :=
    evalExpr_var_hit _ _ _ (mkHeapEnv_child _ _ _ _ _ _ _ _ _ _)
  have hreadR := evalExpr_stdVecAt_some _ _ _ _ _ _ hv hroot hgr
  have huR : envUpdate
      (mkHeapEnv vL n i last B root child other aR aC) "aR"
      (.i32 a) =
      some (mkHeapEnv vL n i last B root child other a aC) := by
    simp [mkHeapEnv, envExtend, envUpdate]
  have hassignR := evalStmtFuel_assign F "aR"
    (.stdVecAt "v" (.var "root"))
    (mkHeapEnv vL n i last B root child other aR aC) _ _ hreadR huR
  have hchild2 : evalExpr (.var "child")
      (mkHeapEnv vL n i last B root child other a aC) =
      .ok (.u64 child) :=
    evalExpr_var_hit _ _ _
      (mkHeapEnv_child _ _ _ _ _ _ _ _ _ _)
  have hv2 : envLookup
      (mkHeapEnv vL n i last B root child other a aC) "v" =
      some (.stdVecVal vL) :=
    mkHeapEnv_v _ _ _ _ _ _ _ _ _ _
  have hreadC := evalExpr_stdVecAt_some _ _ _ _ _ _ hv2 hchild2 hgc
  have huC : envUpdate
      (mkHeapEnv vL n i last B root child other a aC) "aC"
      (.i32 b) =
      some (mkHeapEnv vL n i last B root child other a b) := by
    simp [mkHeapEnv, envExtend, envUpdate]
  have hassignC := evalStmtFuel_assign F "aC"
    (.stdVecAt "v" (.var "child"))
    (mkHeapEnv vL n i last B root child other a aC) _ _ hreadC huC
  have haR : evalExpr (.var "aR")
      (mkHeapEnv vL n i last B root child other a b) =
      .ok (.i32 a) :=
    evalExpr_var_hit _ _ _ (mkHeapEnv_aR _ _ _ _ _ _ _ _ _ _)
  have haC : evalExpr (.var "aC")
      (mkHeapEnv vL n i last B root child other a b) =
      .ok (.i32 b) :=
    evalExpr_var_hit _ _ _ (mkHeapEnv_aC _ _ _ _ _ _ _ _ _ _)
  have hcond := evalExpr_slt_i32 _ _ _ _ _ haR haC
  rw [hlt] at hcond
  have hbrk : evalStmtFuel F .break_
      (mkHeapEnv vL n i last B root child other a b) =
      .ok (mkHeapEnv vL n i last B root child other a b,
        .broke) := by
    cases F <;> simp [evalStmtFuel, evalStmtZero, evalStmtWith]
  rw [hbody]
  exact (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hassignR
    (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hassignC
      ((evalStmtFuel_if_false F _ _ _ _ hcond).trans hbrk)))

/-- Swap misses on the root read. -/
theorem siftSwap_errR (F : Nat) (vL : List (BitVec 32))
    (n i last B root child other : BitVec 64) (aR aC : BitVec 32)
    (hgr : vL[root.toNat]? = none) :
    evalStmtFuel F siftSwap
      (mkHeapEnv vL n i last B root child other aR aC) =
      .error .OOB := by
  have hbody : siftSwap =
      (.seq (.assign "aR" (.stdVecAt "v" (.var "root")))
      (.seq (.assign "aC" (.stdVecAt "v" (.var "child")))
      (.if_ (.slt (.var "aR") (.var "aC"))
        (.seq (.vecSet "v" (.var "root") (.var "aC"))
          (.seq (.vecSet "v" (.var "child") (.var "aR"))
            (.assign "root" (.var "child"))))
        .break_))) := rfl
  have hv : envLookup
      (mkHeapEnv vL n i last B root child other aR aC) "v" =
      some (.stdVecVal vL) :=
    mkHeapEnv_v _ _ _ _ _ _ _ _ _ _
  have hroot : evalExpr (.var "root")
      (mkHeapEnv vL n i last B root child other aR aC) =
      .ok (.u64 root) :=
    evalExpr_var_hit _ _ _ (mkHeapEnv_root _ _ _ _ _ _ _ _ _ _)
  have herr : evalExpr (.stdVecAt "v" (.var "root"))
      (mkHeapEnv vL n i last B root child other aR aC) =
      .error .OOB :=
    evalExpr_stdVecAt_oob _ _ _ _ _ hv hroot hgr
  have herrS : evalStmtFuel F
      (.assign "aR" (.stdVecAt "v" (.var "root")))
      (mkHeapEnv vL n i last B root child other aR aC) =
      .error .OOB := by
    cases F <;> simp only [evalStmtFuel, evalStmtZero, evalStmtWith, herr]
  rw [hbody]
  exact evalStmtFuel_seq_err F _ _ _ _ herrS

/-- Swap misses on the child read (root read fine). -/
theorem siftSwap_errC (F : Nat) (vL : List (BitVec 32))
    (n i last B root child other : BitVec 64) (aR aC : BitVec 32)
    (a : BitVec 32)
    (hgr : vL[root.toNat]? = some a)
    (hgc : vL[child.toNat]? = none) :
    evalStmtFuel F siftSwap
      (mkHeapEnv vL n i last B root child other aR aC) =
      .error .OOB := by
  have hbody : siftSwap =
      (.seq (.assign "aR" (.stdVecAt "v" (.var "root")))
      (.seq (.assign "aC" (.stdVecAt "v" (.var "child")))
      (.if_ (.slt (.var "aR") (.var "aC"))
        (.seq (.vecSet "v" (.var "root") (.var "aC"))
          (.seq (.vecSet "v" (.var "child") (.var "aR"))
            (.assign "root" (.var "child"))))
        .break_))) := rfl
  have hv : envLookup
      (mkHeapEnv vL n i last B root child other aR aC) "v" =
      some (.stdVecVal vL) :=
    mkHeapEnv_v _ _ _ _ _ _ _ _ _ _
  have hroot : evalExpr (.var "root")
      (mkHeapEnv vL n i last B root child other aR aC) =
      .ok (.u64 root) :=
    evalExpr_var_hit _ _ _ (mkHeapEnv_root _ _ _ _ _ _ _ _ _ _)
  have hreadR := evalExpr_stdVecAt_some _ _ _ _ _ _ hv hroot hgr
  have huR : envUpdate
      (mkHeapEnv vL n i last B root child other aR aC) "aR"
      (.i32 a) =
      some (mkHeapEnv vL n i last B root child other a aC) := by
    simp [mkHeapEnv, envExtend, envUpdate]
  have hassignR := evalStmtFuel_assign F "aR"
    (.stdVecAt "v" (.var "root"))
    (mkHeapEnv vL n i last B root child other aR aC) _ _ hreadR huR
  have hchild : evalExpr (.var "child")
      (mkHeapEnv vL n i last B root child other a aC) =
      .ok (.u64 child) :=
    evalExpr_var_hit _ _ _ (mkHeapEnv_child _ _ _ _ _ _ _ _ _ _)
  have hv2 : envLookup
      (mkHeapEnv vL n i last B root child other a aC) "v" =
      some (.stdVecVal vL) :=
    mkHeapEnv_v _ _ _ _ _ _ _ _ _ _
  have herr : evalExpr (.stdVecAt "v" (.var "child"))
      (mkHeapEnv vL n i last B root child other a aC) =
      .error .OOB :=
    evalExpr_stdVecAt_oob _ _ _ _ _ hv2 hchild hgc
  have herrS : evalStmtFuel F
      (.assign "aC" (.stdVecAt "v" (.var "child")))
      (mkHeapEnv vL n i last B root child other a aC) =
      .error .OOB := by
    cases F <;> simp only [evalStmtFuel, evalStmtZero, evalStmtWith, herr]
  rw [hbody]
  have hseq : evalStmtFuel F
      (.seq (.assign "aC" (.stdVecAt "v" (.var "child")))
        (.if_ (.slt (.var "aR") (.var "aC"))
          (.seq (.vecSet "v" (.var "root") (.var "aC"))
            (.seq (.vecSet "v" (.var "child") (.var "aR"))
              (.assign "root" (.var "child"))))
          .break_))
      (mkHeapEnv vL n i last B root child other a aC) =
      .error .OOB :=
    evalStmtFuel_seq_err F _ _ _ _ herrS
  exact evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hassignR hseq

/-- Swap taken on aliased indices (`root = child`, the wraparound
    corner): both stores hit the same cell, the net effect is
    `v[root] := a` with the cursor unmoved. -/
theorem siftSwap_swap_alias (F : Nat) (vL : List (BitVec 32))
    (n i last B root child other : BitVec 64) (aR aC : BitVec 32)
    (a b : BitVec 32)
    (hgr : vL[root.toNat]? = some a)
    (hgc : vL[child.toNat]? = some b)
    (hal : root.toNat = child.toNat)
    (hlt : a.slt b = true) :
    evalStmtFuel F siftSwap
      (mkHeapEnv vL n i last B root child other aR aC) =
      .ok (mkHeapEnv ((vL.set root.toNat b).set child.toNat a)
        n i last B child child other a b, .fellThrough) := by
  have hbody : siftSwap =
      (.seq (.assign "aR" (.stdVecAt "v" (.var "root")))
      (.seq (.assign "aC" (.stdVecAt "v" (.var "child")))
      (.if_ (.slt (.var "aR") (.var "aC"))
        (.seq (.vecSet "v" (.var "root") (.var "aC"))
          (.seq (.vecSet "v" (.var "child") (.var "aR"))
            (.assign "root" (.var "child"))))
        .break_))) := rfl
  have hv : envLookup
      (mkHeapEnv vL n i last B root child other aR aC) "v" =
      some (.stdVecVal vL) :=
    mkHeapEnv_v _ _ _ _ _ _ _ _ _ _
  have hroot : evalExpr (.var "root")
      (mkHeapEnv vL n i last B root child other aR aC) =
      .ok (.u64 root) :=
    evalExpr_var_hit _ _ _ (mkHeapEnv_root _ _ _ _ _ _ _ _ _ _)
  have hchild : evalExpr (.var "child")
      (mkHeapEnv vL n i last B root child other aR aC) =
      .ok (.u64 child) :=
    evalExpr_var_hit _ _ _ (mkHeapEnv_child _ _ _ _ _ _ _ _ _ _)
  have hreadR := evalExpr_stdVecAt_some _ _ _ _ _ _ hv hroot hgr
  have huR : envUpdate
      (mkHeapEnv vL n i last B root child other aR aC) "aR"
      (.i32 a) =
      some (mkHeapEnv vL n i last B root child other a aC) := by
    simp [mkHeapEnv, envExtend, envUpdate]
  have hassignR := evalStmtFuel_assign F "aR"
    (.stdVecAt "v" (.var "root"))
    (mkHeapEnv vL n i last B root child other aR aC) _ _ hreadR huR
  have hchild2 : evalExpr (.var "child")
      (mkHeapEnv vL n i last B root child other a aC) =
      .ok (.u64 child) :=
    evalExpr_var_hit _ _ _
      (mkHeapEnv_child _ _ _ _ _ _ _ _ _ _)
  have hv2 : envLookup
      (mkHeapEnv vL n i last B root child other a aC) "v" =
      some (.stdVecVal vL) :=
    mkHeapEnv_v _ _ _ _ _ _ _ _ _ _
  have hreadC := evalExpr_stdVecAt_some _ _ _ _ _ _ hv2 hchild2 hgc
  have huC : envUpdate
      (mkHeapEnv vL n i last B root child other a aC) "aC"
      (.i32 b) =
      some (mkHeapEnv vL n i last B root child other a b) := by
    simp [mkHeapEnv, envExtend, envUpdate]
  have hassignC := evalStmtFuel_assign F "aC"
    (.stdVecAt "v" (.var "child"))
    (mkHeapEnv vL n i last B root child other a aC) _ _ hreadC huC
  have haR : evalExpr (.var "aR")
      (mkHeapEnv vL n i last B root child other a b) =
      .ok (.i32 a) :=
    evalExpr_var_hit _ _ _ (mkHeapEnv_aR _ _ _ _ _ _ _ _ _ _)
  have haC : evalExpr (.var "aC")
      (mkHeapEnv vL n i last B root child other a b) =
      .ok (.i32 b) :=
    evalExpr_var_hit _ _ _ (mkHeapEnv_aC _ _ _ _ _ _ _ _ _ _)
  have hcond := evalExpr_slt_i32 _ _ _ _ _ haR haC
  rw [hlt] at hcond
  have hroot2 : evalExpr (.var "root")
      (mkHeapEnv vL n i last B root child other a b) =
      .ok (.u64 root) :=
    evalExpr_var_hit _ _ _ (mkHeapEnv_root _ _ _ _ _ _ _ _ _ _)
  have hchild3 : evalExpr (.var "child")
      (mkHeapEnv vL n i last B root child other a b) =
      .ok (.u64 child) :=
    evalExpr_var_hit _ _ _ (mkHeapEnv_child _ _ _ _ _ _ _ _ _ _)
  have hv3 : envLookup
      (mkHeapEnv vL n i last B root child other a b) "v" =
      some (.stdVecVal vL) :=
    mkHeapEnv_v _ _ _ _ _ _ _ _ _ _
  have huRw : envUpdate
      (mkHeapEnv vL n i last B root child other a b) "v"
      (.stdVecVal (vL.set root.toNat b)) =
      some (mkHeapEnv (vL.set root.toNat b) n i last B root child
        other a b) := by
    simp [mkHeapEnv, envExtend, envUpdate]
  have hsetR := evalStmtFuel_vecSet F "v" (.var "root") (.var "aC")
    (mkHeapEnv vL n i last B root child other a b)
    root b vL a _ hroot2 haC hv3 hgr huRw
  have hchild4 : evalExpr (.var "child")
      (mkHeapEnv (vL.set root.toNat b) n i last B root child other
        a b) =
      .ok (.u64 child) :=
    evalExpr_var_hit _ _ _ (mkHeapEnv_child _ _ _ _ _ _ _ _ _ _)
  have haR2 : evalExpr (.var "aR")
      (mkHeapEnv (vL.set root.toNat b) n i last B root child other
        a b) =
      .ok (.i32 a) :=
    evalExpr_var_hit _ _ _ (mkHeapEnv_aR _ _ _ _ _ _ _ _ _ _)
  have hv4 : envLookup
      (mkHeapEnv (vL.set root.toNat b) n i last B root child other
        a b) "v" =
      some (.stdVecVal (vL.set root.toNat b)) :=
    mkHeapEnv_v _ _ _ _ _ _ _ _ _ _
  have hltRoot : root.toNat < vL.length :=
    (List.getElem?_eq_some_iff.mp hgr).1
  have hget2 : ((vL.set root.toNat b)[child.toNat]? = some b) := by
    rw [← hal]
    exact List.getElem?_set_self hltRoot
  have huCw : envUpdate
      (mkHeapEnv (vL.set root.toNat b) n i last B root child other
        a b) "v"
      (.stdVecVal ((vL.set root.toNat b).set child.toNat a)) =
      some (mkHeapEnv ((vL.set root.toNat b).set child.toNat a) n i
        last B root child other a b) := by
    simp [mkHeapEnv, envExtend, envUpdate]
  have hsetC := evalStmtFuel_vecSet F "v" (.var "child") (.var "aR")
    (mkHeapEnv (vL.set root.toNat b) n i last B root child other
      a b)
    child a (vL.set root.toNat b) b _
    hchild4 haR2 hv4 hget2 huCw
  have hchild5 : evalExpr (.var "child")
      (mkHeapEnv ((vL.set root.toNat b).set child.toNat a) n i last
        B root child other a b) =
      .ok (.u64 child) :=
    evalExpr_var_hit _ _ _ (mkHeapEnv_child _ _ _ _ _ _ _ _ _ _)
  have hrootEq : root = child := BitVec.eq_of_toNat_eq hal
  have huRt : envUpdate
      (mkHeapEnv ((vL.set root.toNat b).set child.toNat a) n i last
        B root child other a b) "root" (.u64 child) =
      some (mkHeapEnv ((vL.set root.toNat b).set child.toNat a) n i
        last B child child other a b) := by
    simp [mkHeapEnv, envExtend, envUpdate, hrootEq]
  have hassignRt := evalStmtFuel_assign F "root" (.var "child")
    (mkHeapEnv ((vL.set root.toNat b).set child.toNat a) n i last
      B root child other a b) _ _ hchild5 huRt
  rw [hbody]
  exact (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hassignR
    (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hassignC
      ((evalStmtFuel_if_true F _ _ _ _ hcond).trans
        ((evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hsetR
          (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hsetC
            hassignRt))))))


/-- Step 1.7 generic-lowering twin body for `heap_sort`:
    guard-spliced sifts, hazard-hoisted swap temps, frozen
    sift-child `tif` conditions. Pinned by `beqStmt` in the
    emitter matcher twin. -/
def heapSortBodyGen : CStmt :=
  .seq
            (.let_ "i" (.u 64) (.var "n"))
            (.seq
              (.while_
                (.une (.var "i") (.lit (.u64 (BitVec.ofNat 64 0))))
                (.seq
                  (.let_
                    "root"
                    (.u 64)
                    (.usub (.var "i") (.lit (.u64 (BitVec.ofNat 64 1)))))
                  (.seq
                    (.while_
                      (.lit (.b true))
                      (.seq
                        (.let_
                          "t1"
                          (.bool)
                          (.tif
                            (.ult
                              (.uadd
                                (.uadd
                                  (.umul (.var "root") (.lit (.u64 (BitVec.ofNat 64 2))))
                                  (.lit (.u64 (BitVec.ofNat 64 1))))
                                (.lit (.u64 (BitVec.ofNat 64 1))))
                              (.var "n"))
                            (.slt
                              (.stdVecAt
                                "v"
                                (.uadd
                                  (.umul (.var "root") (.lit (.u64 (BitVec.ofNat 64 2))))
                                  (.lit (.u64 (BitVec.ofNat 64 1)))))
                              (.stdVecAt
                                "v"
                                (.uadd
                                  (.uadd
                                    (.umul (.var "root") (.lit (.u64 (BitVec.ofNat 64 2))))
                                    (.lit (.u64 (BitVec.ofNat 64 1))))
                                  (.lit (.u64 (BitVec.ofNat 64 1))))))
                            (.lit (.b false))))
                        (.seq
                          (.let_ "t" (.i 32) (.stdVecAt "v" (.var "root")))
                          (.seq
                            (.if_
                              (.tif
                                (.ult
                                  (.uadd
                                    (.umul (.var "root") (.lit (.u64 (BitVec.ofNat 64 2))))
                                    (.lit (.u64 (BitVec.ofNat 64 1))))
                                  (.var "n"))
                                (.lit (.b false))
                                (.lit (.b true)))
                              (.break_)
                              (.skip))
                            (.seq
                              (.if_
                                (.ult
                                  (.uadd
                                    (.uadd
                                      (.umul (.var "root") (.lit (.u64 (BitVec.ofNat 64 2))))
                                      (.lit (.u64 (BitVec.ofNat 64 1))))
                                    (.lit (.u64 (BitVec.ofNat 64 1))))
                                  (.var "n"))
                                (.seq
                                  (.if_
                                    (.ult
                                      (.uadd
                                        (.uadd
                                          (.umul (.var "root") (.lit (.u64 (BitVec.ofNat 64 2))))
                                          (.lit (.u64 (BitVec.ofNat 64 1))))
                                        (.lit (.u64 (BitVec.ofNat 64 1))))
                                      (.stdVecLen "v"))
                                    (.skip)
                                    (.fail))
                                  (.if_
                                    (.ult
                                      (.uadd
                                        (.umul (.var "root") (.lit (.u64 (BitVec.ofNat 64 2))))
                                        (.lit (.u64 (BitVec.ofNat 64 1))))
                                      (.stdVecLen "v"))
                                    (.skip)
                                    (.fail)))
                                (.skip))
                              (.seq
                                (.if_
                                  (.ult (.var "root") (.stdVecLen "v"))
                                  (.skip)
                                  (.fail))
                                (.seq
                                  (.if_
                                    (.ult
                                      (.tif
                                        (.tif
                                          (.ult
                                            (.uadd
                                              (.uadd
                                                (.umul
                                                  (.var "root")
                                                  (.lit (.u64 (BitVec.ofNat 64 2))))
                                                (.lit (.u64 (BitVec.ofNat 64 1))))
                                              (.lit (.u64 (BitVec.ofNat 64 1))))
                                            (.var "n"))
                                          (.slt
                                            (.stdVecAt
                                              "v"
                                              (.uadd
                                                (.umul
                                                  (.var "root")
                                                  (.lit (.u64 (BitVec.ofNat 64 2))))
                                                (.lit (.u64 (BitVec.ofNat 64 1)))))
                                            (.stdVecAt
                                              "v"
                                              (.uadd
                                                (.uadd
                                                  (.umul
                                                    (.var "root")
                                                    (.lit (.u64 (BitVec.ofNat 64 2))))
                                                  (.lit (.u64 (BitVec.ofNat 64 1))))
                                                (.lit (.u64 (BitVec.ofNat 64 1))))))
                                          (.lit (.b false)))
                                        (.uadd
                                          (.uadd
                                            (.umul (.var "root") (.lit (.u64 (BitVec.ofNat 64 2))))
                                            (.lit (.u64 (BitVec.ofNat 64 1))))
                                          (.lit (.u64 (BitVec.ofNat 64 1))))
                                        (.uadd
                                          (.umul (.var "root") (.lit (.u64 (BitVec.ofNat 64 2))))
                                          (.lit (.u64 (BitVec.ofNat 64 1)))))
                                      (.stdVecLen "v"))
                                    (.skip)
                                    (.fail))
                                  (.seq
                                    (.if_
                                      (.tif
                                        (.slt
                                          (.stdVecAt "v" (.var "root"))
                                          (.stdVecAt
                                            "v"
                                            (.tif
                                              (.tif
                                                (.ult
                                                  (.uadd
                                                    (.uadd
                                                      (.umul
                                                        (.var "root")
                                                        (.lit (.u64 (BitVec.ofNat 64 2))))
                                                      (.lit (.u64 (BitVec.ofNat 64 1))))
                                                    (.lit (.u64 (BitVec.ofNat 64 1))))
                                                  (.var "n"))
                                                (.slt
                                                  (.stdVecAt
                                                    "v"
                                                    (.uadd
                                                      (.umul
                                                        (.var "root")
                                                        (.lit (.u64 (BitVec.ofNat 64 2))))
                                                      (.lit (.u64 (BitVec.ofNat 64 1)))))
                                                  (.stdVecAt
                                                    "v"
                                                    (.uadd
                                                      (.uadd
                                                        (.umul
                                                          (.var "root")
                                                          (.lit (.u64 (BitVec.ofNat 64 2))))
                                                        (.lit (.u64 (BitVec.ofNat 64 1))))
                                                      (.lit (.u64 (BitVec.ofNat 64 1))))))
                                                (.lit (.b false)))
                                              (.uadd
                                                (.uadd
                                                  (.umul
                                                    (.var "root")
                                                    (.lit (.u64 (BitVec.ofNat 64 2))))
                                                  (.lit (.u64 (BitVec.ofNat 64 1))))
                                                (.lit (.u64 (BitVec.ofNat 64 1))))
                                              (.uadd
                                                (.umul
                                                  (.var "root")
                                                  (.lit (.u64 (BitVec.ofNat 64 2))))
                                                (.lit (.u64 (BitVec.ofNat 64 1)))))))
                                        (.lit (.b false))
                                        (.lit (.b true)))
                                      (.break_)
                                      (.skip))
                                    (.seq
                                      (.if_
                                        (.ult (.var "root") (.stdVecLen "v"))
                                        (.skip)
                                        (.fail))
                                      (.seq
                                        (.if_
                                          (.ult
                                            (.tif
                                              (.tif
                                                (.ult
                                                  (.uadd
                                                    (.uadd
                                                      (.umul
                                                        (.var "root")
                                                        (.lit (.u64 (BitVec.ofNat 64 2))))
                                                      (.lit (.u64 (BitVec.ofNat 64 1))))
                                                    (.lit (.u64 (BitVec.ofNat 64 1))))
                                                  (.var "n"))
                                                (.slt
                                                  (.stdVecAt
                                                    "v"
                                                    (.uadd
                                                      (.umul
                                                        (.var "root")
                                                        (.lit (.u64 (BitVec.ofNat 64 2))))
                                                      (.lit (.u64 (BitVec.ofNat 64 1)))))
                                                  (.stdVecAt
                                                    "v"
                                                    (.uadd
                                                      (.uadd
                                                        (.umul
                                                          (.var "root")
                                                          (.lit (.u64 (BitVec.ofNat 64 2))))
                                                        (.lit (.u64 (BitVec.ofNat 64 1))))
                                                      (.lit (.u64 (BitVec.ofNat 64 1))))))
                                                (.lit (.b false)))
                                              (.uadd
                                                (.uadd
                                                  (.umul
                                                    (.var "root")
                                                    (.lit (.u64 (BitVec.ofNat 64 2))))
                                                  (.lit (.u64 (BitVec.ofNat 64 1))))
                                                (.lit (.u64 (BitVec.ofNat 64 1))))
                                              (.uadd
                                                (.umul
                                                  (.var "root")
                                                  (.lit (.u64 (BitVec.ofNat 64 2))))
                                                (.lit (.u64 (BitVec.ofNat 64 1)))))
                                            (.stdVecLen "v"))
                                          (.skip)
                                          (.fail))
                                        (.seq
                                          (.if_
                                            (.ult (.var "root") (.stdVecLen "v"))
                                            (.skip)
                                            (.fail))
                                          (.seq
                                            (.vecSet
                                              "v"
                                              (.var "root")
                                              (.stdVecAt
                                                "v"
                                                (.tif
                                                  (.tif
                                                    (.ult
                                                      (.uadd
                                                        (.uadd
                                                          (.umul
                                                            (.var "root")
                                                            (.lit (.u64 (BitVec.ofNat 64 2))))
                                                          (.lit (.u64 (BitVec.ofNat 64 1))))
                                                        (.lit (.u64 (BitVec.ofNat 64 1))))
                                                      (.var "n"))
                                                    (.slt
                                                      (.stdVecAt
                                                        "v"
                                                        (.uadd
                                                          (.umul
                                                            (.var "root")
                                                            (.lit (.u64 (BitVec.ofNat 64 2))))
                                                          (.lit (.u64 (BitVec.ofNat 64 1)))))
                                                      (.stdVecAt
                                                        "v"
                                                        (.uadd
                                                          (.uadd
                                                            (.umul
                                                              (.var "root")
                                                              (.lit (.u64 (BitVec.ofNat 64 2))))
                                                            (.lit (.u64 (BitVec.ofNat 64 1))))
                                                          (.lit (.u64 (BitVec.ofNat 64 1))))))
                                                    (.lit (.b false)))
                                                  (.uadd
                                                    (.uadd
                                                      (.umul
                                                        (.var "root")
                                                        (.lit (.u64 (BitVec.ofNat 64 2))))
                                                      (.lit (.u64 (BitVec.ofNat 64 1))))
                                                    (.lit (.u64 (BitVec.ofNat 64 1))))
                                                  (.uadd
                                                    (.umul
                                                      (.var "root")
                                                      (.lit (.u64 (BitVec.ofNat 64 2))))
                                                    (.lit (.u64 (BitVec.ofNat 64 1)))))))
                                            (.seq
                                              (.if_
                                                (.ult
                                                  (.tif
                                                    (.tif
                                                      (.ult
                                                        (.uadd
                                                          (.uadd
                                                            (.umul
                                                              (.var "root")
                                                              (.lit (.u64 (BitVec.ofNat 64 2))))
                                                            (.lit (.u64 (BitVec.ofNat 64 1))))
                                                          (.lit (.u64 (BitVec.ofNat 64 1))))
                                                        (.var "n"))
                                                      (.slt
                                                        (.stdVecAt
                                                          "v"
                                                          (.uadd
                                                            (.umul
                                                              (.var "root")
                                                              (.lit (.u64 (BitVec.ofNat 64 2))))
                                                            (.lit (.u64 (BitVec.ofNat 64 1)))))
                                                        (.stdVecAt
                                                          "v"
                                                          (.uadd
                                                            (.uadd
                                                              (.umul
                                                                (.var "root")
                                                                (.lit (.u64 (BitVec.ofNat 64 2))))
                                                              (.lit (.u64 (BitVec.ofNat 64 1))))
                                                            (.lit (.u64 (BitVec.ofNat 64 1))))))
                                                      (.lit (.b false)))
                                                    (.uadd
                                                      (.uadd
                                                        (.umul
                                                          (.var "root")
                                                          (.lit (.u64 (BitVec.ofNat 64 2))))
                                                        (.lit (.u64 (BitVec.ofNat 64 1))))
                                                      (.lit (.u64 (BitVec.ofNat 64 1))))
                                                    (.uadd
                                                      (.umul
                                                        (.var "root")
                                                        (.lit (.u64 (BitVec.ofNat 64 2))))
                                                      (.lit (.u64 (BitVec.ofNat 64 1)))))
                                                  (.stdVecLen "v"))
                                                (.skip)
                                                (.fail))
                                              (.seq
                                                (.vecSet
                                                  "v"
                                                  (.tif
                                                    (.tif
                                                      (.ult
                                                        (.uadd
                                                          (.uadd
                                                            (.umul
                                                              (.var "root")
                                                              (.lit (.u64 (BitVec.ofNat 64 2))))
                                                            (.lit (.u64 (BitVec.ofNat 64 1))))
                                                          (.lit (.u64 (BitVec.ofNat 64 1))))
                                                        (.var "n"))
                                                      (.slt
                                                        (.stdVecAt
                                                          "v"
                                                          (.uadd
                                                            (.umul
                                                              (.var "root")
                                                              (.lit (.u64 (BitVec.ofNat 64 2))))
                                                            (.lit (.u64 (BitVec.ofNat 64 1)))))
                                                        (.stdVecAt
                                                          "v"
                                                          (.uadd
                                                            (.uadd
                                                              (.umul
                                                                (.var "root")
                                                                (.lit (.u64 (BitVec.ofNat 64 2))))
                                                              (.lit (.u64 (BitVec.ofNat 64 1))))
                                                            (.lit (.u64 (BitVec.ofNat 64 1))))))
                                                      (.lit (.b false)))
                                                    (.uadd
                                                      (.uadd
                                                        (.umul
                                                          (.var "root")
                                                          (.lit (.u64 (BitVec.ofNat 64 2))))
                                                        (.lit (.u64 (BitVec.ofNat 64 1))))
                                                      (.lit (.u64 (BitVec.ofNat 64 1))))
                                                    (.uadd
                                                      (.umul
                                                        (.var "root")
                                                        (.lit (.u64 (BitVec.ofNat 64 2))))
                                                      (.lit (.u64 (BitVec.ofNat 64 1)))))
                                                  (.var "t"))
                                                (.assign
                                                  "root"
                                                  (.tif
                                                    (.var "t1")
                                                    (.uadd
                                                      (.uadd
                                                        (.umul
                                                          (.var "root")
                                                          (.lit (.u64 (BitVec.ofNat 64 2))))
                                                        (.lit (.u64 (BitVec.ofNat 64 1))))
                                                      (.lit (.u64 (BitVec.ofNat 64 1))))
                                                    (.uadd
                                                      (.umul
                                                        (.var "root")
                                                        (.lit (.u64 (BitVec.ofNat 64 2))))
                                                      (.lit (.u64 (BitVec.ofNat 64 1))))))))))))))))))))
                    (.assign "i" (.usub (.var "i") (.lit (.u64 (BitVec.ofNat 64 1))))))))
              (.seq
                (.let_ "last" (.u 64) (.var "n"))
                (.seq
                  (.let_ "root" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
                  (.seq
                    (.while_
                      (.une (.var "last") (.lit (.u64 (BitVec.ofNat 64 0))))
                      (.seq
                        (.let_ "t" (.i 32) (.stdVecAt "v" (.lit (.u64 (BitVec.ofNat 64 0)))))
                        (.seq
                          (.if_
                            (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.stdVecLen "v"))
                            (.skip)
                            (.fail))
                          (.seq
                            (.if_
                              (.ult
                                (.usub (.var "last") (.lit (.u64 (BitVec.ofNat 64 1))))
                                (.stdVecLen "v"))
                              (.skip)
                              (.fail))
                            (.seq
                              (.if_
                                (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.stdVecLen "v"))
                                (.skip)
                                (.fail))
                              (.seq
                                (.vecSet
                                  "v"
                                  (.lit (.u64 (BitVec.ofNat 64 0)))
                                  (.stdVecAt
                                    "v"
                                    (.usub (.var "last") (.lit (.u64 (BitVec.ofNat 64 1))))))
                                (.seq
                                  (.if_
                                    (.ult
                                      (.usub (.var "last") (.lit (.u64 (BitVec.ofNat 64 1))))
                                      (.stdVecLen "v"))
                                    (.skip)
                                    (.fail))
                                  (.seq
                                    (.vecSet
                                      "v"
                                      (.usub (.var "last") (.lit (.u64 (BitVec.ofNat 64 1))))
                                      (.var "t"))
                                    (.seq
                                      (.let_ "t" (.i 32) (.var "t"))
                                      (.seq
                                        (.assign "root" (.lit (.u64 (BitVec.ofNat 64 0))))
                                        (.seq
                                          (.while_
                                            (.lit (.b true))
                                            (.seq
                                              (.let_
                                                "t1"
                                                (.bool)
                                                (.tif
                                                  (.ult
                                                    (.uadd
                                                      (.uadd
                                                        (.umul
                                                          (.var "root")
                                                          (.lit (.u64 (BitVec.ofNat 64 2))))
                                                        (.lit (.u64 (BitVec.ofNat 64 1))))
                                                      (.lit (.u64 (BitVec.ofNat 64 1))))
                                                    (.usub
                                                      (.var "last")
                                                      (.lit (.u64 (BitVec.ofNat 64 1)))))
                                                  (.slt
                                                    (.stdVecAt
                                                      "v"
                                                      (.uadd
                                                        (.umul
                                                          (.var "root")
                                                          (.lit (.u64 (BitVec.ofNat 64 2))))
                                                        (.lit (.u64 (BitVec.ofNat 64 1)))))
                                                    (.stdVecAt
                                                      "v"
                                                      (.uadd
                                                        (.uadd
                                                          (.umul
                                                            (.var "root")
                                                            (.lit (.u64 (BitVec.ofNat 64 2))))
                                                          (.lit (.u64 (BitVec.ofNat 64 1))))
                                                        (.lit (.u64 (BitVec.ofNat 64 1))))))
                                                  (.lit (.b false))))
                                              (.seq
                                                (.let_ "t2" (.i 32) (.stdVecAt "v" (.var "root")))
                                                (.seq
                                                  (.if_
                                                    (.tif
                                                      (.ult
                                                        (.uadd
                                                          (.umul
                                                            (.var "root")
                                                            (.lit (.u64 (BitVec.ofNat 64 2))))
                                                          (.lit (.u64 (BitVec.ofNat 64 1))))
                                                        (.usub
                                                          (.var "last")
                                                          (.lit (.u64 (BitVec.ofNat 64 1)))))
                                                      (.lit (.b false))
                                                      (.lit (.b true)))
                                                    (.break_)
                                                    (.skip))
                                                  (.seq
                                                    (.if_
                                                      (.ult
                                                        (.uadd
                                                          (.uadd
                                                            (.umul
                                                              (.var "root")
                                                              (.lit (.u64 (BitVec.ofNat 64 2))))
                                                            (.lit (.u64 (BitVec.ofNat 64 1))))
                                                          (.lit (.u64 (BitVec.ofNat 64 1))))
                                                        (.usub
                                                          (.var "last")
                                                          (.lit (.u64 (BitVec.ofNat 64 1)))))
                                                      (.seq
                                                        (.if_
                                                          (.ult
                                                            (.uadd
                                                              (.uadd
                                                                (.umul
                                                                  (.var "root")
                                                                  (.lit (.u64 (BitVec.ofNat 64 2))))
                                                                (.lit (.u64 (BitVec.ofNat 64 1))))
                                                              (.lit (.u64 (BitVec.ofNat 64 1))))
                                                            (.stdVecLen "v"))
                                                          (.skip)
                                                          (.fail))
                                                        (.if_
                                                          (.ult
                                                            (.uadd
                                                              (.umul
                                                                (.var "root")
                                                                (.lit (.u64 (BitVec.ofNat 64 2))))
                                                              (.lit (.u64 (BitVec.ofNat 64 1))))
                                                            (.stdVecLen "v"))
                                                          (.skip)
                                                          (.fail)))
                                                      (.skip))
                                                    (.seq
                                                      (.if_
                                                        (.ult (.var "root") (.stdVecLen "v"))
                                                        (.skip)
                                                        (.fail))
                                                      (.seq
                                                        (.if_
                                                          (.ult
                                                            (.tif
                                                              (.tif
                                                                (.ult
                                                                  (.uadd
                                                                    (.uadd
                                                                      (.umul
                                                                        (.var "root")
                                                                        (.lit (.u64 (BitVec.ofNat 64 2))))
                                                                      (.lit (.u64 (BitVec.ofNat 64 1))))
                                                                    (.lit (.u64 (BitVec.ofNat 64 1))))
                                                                  (.usub
                                                                    (.var "last")
                                                                    (.lit (.u64 (BitVec.ofNat 64 1)))))
                                                                (.slt
                                                                  (.stdVecAt
                                                                    "v"
                                                                    (.uadd
                                                                      (.umul
                                                                        (.var "root")
                                                                        (.lit (.u64 (BitVec.ofNat 64 2))))
                                                                      (.lit (.u64 (BitVec.ofNat 64 1)))))
                                                                  (.stdVecAt
                                                                    "v"
                                                                    (.uadd
                                                                      (.uadd
                                                                        (.umul
                                                                          (.var "root")
                                                                          (.lit (.u64 (BitVec.ofNat 64 2))))
                                                                        (.lit (.u64 (BitVec.ofNat 64 1))))
                                                                      (.lit (.u64 (BitVec.ofNat 64 1))))))
                                                                (.lit (.b false)))
                                                              (.uadd
                                                                (.uadd
                                                                  (.umul
                                                                    (.var "root")
                                                                    (.lit (.u64 (BitVec.ofNat 64 2))))
                                                                  (.lit (.u64 (BitVec.ofNat 64 1))))
                                                                (.lit (.u64 (BitVec.ofNat 64 1))))
                                                              (.uadd
                                                                (.umul
                                                                  (.var "root")
                                                                  (.lit (.u64 (BitVec.ofNat 64 2))))
                                                                (.lit (.u64 (BitVec.ofNat 64 1)))))
                                                            (.stdVecLen "v"))
                                                          (.skip)
                                                          (.fail))
                                                        (.seq
                                                          (.if_
                                                            (.tif
                                                              (.slt
                                                                (.stdVecAt "v" (.var "root"))
                                                                (.stdVecAt
                                                                  "v"
                                                                  (.tif
                                                                    (.tif
                                                                      (.ult
                                                                        (.uadd
                                                                          (.uadd
                                                                            (.umul
                                                                              (.var "root")
                                                                              (.lit
                                                                                (.u64 (BitVec.ofNat 64 2))))
                                                                            (.lit
                                                                              (.u64 (BitVec.ofNat 64 1))))
                                                                          (.lit (.u64 (BitVec.ofNat 64 1))))
                                                                        (.usub
                                                                          (.var "last")
                                                                          (.lit (.u64 (BitVec.ofNat 64 1)))))
                                                                      (.slt
                                                                        (.stdVecAt
                                                                          "v"
                                                                          (.uadd
                                                                            (.umul
                                                                              (.var "root")
                                                                              (.lit
                                                                                (.u64 (BitVec.ofNat 64 2))))
                                                                            (.lit
                                                                              (.u64 (BitVec.ofNat 64 1)))))
                                                                        (.stdVecAt
                                                                          "v"
                                                                          (.uadd
                                                                            (.uadd
                                                                              (.umul
                                                                                (.var "root")
                                                                                (.lit
                                                                                  (.u64 (BitVec.ofNat 64 2))))
                                                                              (.lit
                                                                                (.u64 (BitVec.ofNat 64 1))))
                                                                            (.lit
                                                                              (.u64 (BitVec.ofNat 64 1))))))
                                                                      (.lit (.b false)))
                                                                    (.uadd
                                                                      (.uadd
                                                                        (.umul
                                                                          (.var "root")
                                                                          (.lit (.u64 (BitVec.ofNat 64 2))))
                                                                        (.lit (.u64 (BitVec.ofNat 64 1))))
                                                                      (.lit (.u64 (BitVec.ofNat 64 1))))
                                                                    (.uadd
                                                                      (.umul
                                                                        (.var "root")
                                                                        (.lit (.u64 (BitVec.ofNat 64 2))))
                                                                      (.lit (.u64 (BitVec.ofNat 64 1)))))))
                                                              (.lit (.b false))
                                                              (.lit (.b true)))
                                                            (.break_)
                                                            (.skip))
                                                          (.seq
                                                            (.if_
                                                              (.ult (.var "root") (.stdVecLen "v"))
                                                              (.skip)
                                                              (.fail))
                                                            (.seq
                                                              (.if_
                                                                (.ult
                                                                  (.tif
                                                                    (.tif
                                                                      (.ult
                                                                        (.uadd
                                                                          (.uadd
                                                                            (.umul
                                                                              (.var "root")
                                                                              (.lit
                                                                                (.u64 (BitVec.ofNat 64 2))))
                                                                            (.lit
                                                                              (.u64 (BitVec.ofNat 64 1))))
                                                                          (.lit (.u64 (BitVec.ofNat 64 1))))
                                                                        (.usub
                                                                          (.var "last")
                                                                          (.lit (.u64 (BitVec.ofNat 64 1)))))
                                                                      (.slt
                                                                        (.stdVecAt
                                                                          "v"
                                                                          (.uadd
                                                                            (.umul
                                                                              (.var "root")
                                                                              (.lit
                                                                                (.u64 (BitVec.ofNat 64 2))))
                                                                            (.lit
                                                                              (.u64 (BitVec.ofNat 64 1)))))
                                                                        (.stdVecAt
                                                                          "v"
                                                                          (.uadd
                                                                            (.uadd
                                                                              (.umul
                                                                                (.var "root")
                                                                                (.lit
                                                                                  (.u64 (BitVec.ofNat 64 2))))
                                                                              (.lit
                                                                                (.u64 (BitVec.ofNat 64 1))))
                                                                            (.lit
                                                                              (.u64 (BitVec.ofNat 64 1))))))
                                                                      (.lit (.b false)))
                                                                    (.uadd
                                                                      (.uadd
                                                                        (.umul
                                                                          (.var "root")
                                                                          (.lit (.u64 (BitVec.ofNat 64 2))))
                                                                        (.lit (.u64 (BitVec.ofNat 64 1))))
                                                                      (.lit (.u64 (BitVec.ofNat 64 1))))
                                                                    (.uadd
                                                                      (.umul
                                                                        (.var "root")
                                                                        (.lit (.u64 (BitVec.ofNat 64 2))))
                                                                      (.lit (.u64 (BitVec.ofNat 64 1)))))
                                                                  (.stdVecLen "v"))
                                                                (.skip)
                                                                (.fail))
                                                              (.seq
                                                                (.if_
                                                                  (.ult (.var "root") (.stdVecLen "v"))
                                                                  (.skip)
                                                                  (.fail))
                                                                (.seq
                                                                  (.vecSet
                                                                    "v"
                                                                    (.var "root")
                                                                    (.stdVecAt
                                                                      "v"
                                                                      (.tif
                                                                        (.tif
                                                                          (.ult
                                                                            (.uadd
                                                                              (.uadd
                                                                                (.umul
                                                                                  (.var "root")
                                                                                  (.lit
                                                                                    (.u64 (BitVec.ofNat 64 2))))
                                                                                (.lit
                                                                                  (.u64 (BitVec.ofNat 64 1))))
                                                                              (.lit
                                                                                (.u64 (BitVec.ofNat 64 1))))
                                                                            (.usub
                                                                              (.var "last")
                                                                              (.lit
                                                                                (.u64 (BitVec.ofNat 64 1)))))
                                                                          (.slt
                                                                            (.stdVecAt
                                                                              "v"
                                                                              (.uadd
                                                                                (.umul
                                                                                  (.var "root")
                                                                                  (.lit
                                                                                    (.u64 (BitVec.ofNat 64 2))))
                                                                                (.lit
                                                                                  (.u64 (BitVec.ofNat 64 1)))))
                                                                            (.stdVecAt
                                                                              "v"
                                                                              (.uadd
                                                                                (.uadd
                                                                                  (.umul
                                                                                    (.var "root")
                                                                                    (.lit
                                                                                      (.u64 (BitVec.ofNat 64 2))))
                                                                                  (.lit
                                                                                    (.u64 (BitVec.ofNat 64 1))))
                                                                                (.lit
                                                                                  (.u64 (BitVec.ofNat 64 1))))))
                                                                          (.lit (.b false)))
                                                                        (.uadd
                                                                          (.uadd
                                                                            (.umul
                                                                              (.var "root")
                                                                              (.lit
                                                                                (.u64 (BitVec.ofNat 64 2))))
                                                                            (.lit
                                                                              (.u64 (BitVec.ofNat 64 1))))
                                                                          (.lit (.u64 (BitVec.ofNat 64 1))))
                                                                        (.uadd
                                                                          (.umul
                                                                            (.var "root")
                                                                            (.lit
                                                                              (.u64 (BitVec.ofNat 64 2))))
                                                                          (.lit
                                                                            (.u64 (BitVec.ofNat 64 1)))))))
                                                                  (.seq
                                                                    (.if_
                                                                      (.ult
                                                                        (.tif
                                                                          (.tif
                                                                            (.ult
                                                                              (.uadd
                                                                                (.uadd
                                                                                  (.umul
                                                                                    (.var "root")
                                                                                    (.lit
                                                                                      (.u64 (BitVec.ofNat 64 2))))
                                                                                  (.lit
                                                                                    (.u64 (BitVec.ofNat 64 1))))
                                                                                (.lit
                                                                                  (.u64 (BitVec.ofNat 64 1))))
                                                                              (.usub
                                                                                (.var "last")
                                                                                (.lit
                                                                                  (.u64 (BitVec.ofNat 64 1)))))
                                                                            (.slt
                                                                              (.stdVecAt
                                                                                "v"
                                                                                (.uadd
                                                                                  (.umul
                                                                                    (.var "root")
                                                                                    (.lit
                                                                                      (.u64 (BitVec.ofNat 64 2))))
                                                                                  (.lit
                                                                                    (.u64 (BitVec.ofNat 64 1)))))
                                                                              (.stdVecAt
                                                                                "v"
                                                                                (.uadd
                                                                                  (.uadd
                                                                                    (.umul
                                                                                      (.var "root")
                                                                                      (.lit
                                                                                        (.u64
                                                                                          (BitVec.ofNat 64 2))))
                                                                                    (.lit
                                                                                      (.u64 (BitVec.ofNat 64 1))))
                                                                                  (.lit
                                                                                    (.u64 (BitVec.ofNat 64 1))))))
                                                                            (.lit (.b false)))
                                                                          (.uadd
                                                                            (.uadd
                                                                              (.umul
                                                                                (.var "root")
                                                                                (.lit
                                                                                  (.u64 (BitVec.ofNat 64 2))))
                                                                              (.lit
                                                                                (.u64 (BitVec.ofNat 64 1))))
                                                                            (.lit
                                                                              (.u64 (BitVec.ofNat 64 1))))
                                                                          (.uadd
                                                                            (.umul
                                                                              (.var "root")
                                                                              (.lit
                                                                                (.u64 (BitVec.ofNat 64 2))))
                                                                            (.lit
                                                                              (.u64 (BitVec.ofNat 64 1)))))
                                                                        (.stdVecLen "v"))
                                                                      (.skip)
                                                                      (.fail))
                                                                    (.seq
                                                                      (.vecSet
                                                                        "v"
                                                                        (.tif
                                                                          (.tif
                                                                            (.ult
                                                                              (.uadd
                                                                                (.uadd
                                                                                  (.umul
                                                                                    (.var "root")
                                                                                    (.lit
                                                                                      (.u64 (BitVec.ofNat 64 2))))
                                                                                  (.lit
                                                                                    (.u64 (BitVec.ofNat 64 1))))
                                                                                (.lit
                                                                                  (.u64 (BitVec.ofNat 64 1))))
                                                                              (.usub
                                                                                (.var "last")
                                                                                (.lit
                                                                                  (.u64 (BitVec.ofNat 64 1)))))
                                                                            (.slt
                                                                              (.stdVecAt
                                                                                "v"
                                                                                (.uadd
                                                                                  (.umul
                                                                                    (.var "root")
                                                                                    (.lit
                                                                                      (.u64 (BitVec.ofNat 64 2))))
                                                                                  (.lit
                                                                                    (.u64 (BitVec.ofNat 64 1)))))
                                                                              (.stdVecAt
                                                                                "v"
                                                                                (.uadd
                                                                                  (.uadd
                                                                                    (.umul
                                                                                      (.var "root")
                                                                                      (.lit
                                                                                        (.u64
                                                                                          (BitVec.ofNat 64 2))))
                                                                                    (.lit
                                                                                      (.u64 (BitVec.ofNat 64 1))))
                                                                                  (.lit
                                                                                    (.u64 (BitVec.ofNat 64 1))))))
                                                                            (.lit (.b false)))
                                                                          (.uadd
                                                                            (.uadd
                                                                              (.umul
                                                                                (.var "root")
                                                                                (.lit
                                                                                  (.u64 (BitVec.ofNat 64 2))))
                                                                              (.lit
                                                                                (.u64 (BitVec.ofNat 64 1))))
                                                                            (.lit
                                                                              (.u64 (BitVec.ofNat 64 1))))
                                                                          (.uadd
                                                                            (.umul
                                                                              (.var "root")
                                                                              (.lit
                                                                                (.u64 (BitVec.ofNat 64 2))))
                                                                            (.lit
                                                                              (.u64 (BitVec.ofNat 64 1)))))
                                                                        (.var "t2"))
                                                                      (.assign
                                                                        "root"
                                                                        (.tif
                                                                          (.var "t1")
                                                                          (.uadd
                                                                            (.uadd
                                                                              (.umul
                                                                                (.var "root")
                                                                                (.lit
                                                                                  (.u64 (BitVec.ofNat 64 2))))
                                                                              (.lit
                                                                                (.u64 (BitVec.ofNat 64 1))))
                                                                            (.lit
                                                                              (.u64 (BitVec.ofNat 64 1))))
                                                                          (.uadd
                                                                            (.umul
                                                                              (.var "root")
                                                                              (.lit
                                                                                (.u64 (BitVec.ofNat 64 2))))
                                                                            (.lit
                                                                              (.u64
                                                                                (BitVec.ofNat 64 1))))))))))))))))))))
                                          (.seq
                                            (.assign
                                              "last"
                                              (.usub
                                                (.var "last")
                                                (.lit (.u64 (BitVec.ofNat 64 1)))))
                                            (.assign
                                              "root"
                                              (.lit (.u64 (BitVec.ofNat 64 0))))))))))))))))
                    (.return_ (.var "v"))))))
