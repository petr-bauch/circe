/-
Circe.Contracts.VecRemove — stable contract for `vec_remove`
(erase-compress, P2-M9; milestone G, G2).

The kernel proofs (`Circe.Emit.VecRemove`,
`Circe.Transfer.VecRemove`, `Circe.Specs.ScanA`) thread fuel,
environments, layouts, and memory blocks through ~1,400 lines.
Callers should not re-thread any of that. This module is the
public surface:

- `vec_remove_contract`: memory evaluation returns the new
  logical length — the count of survivors — bounded by the
  input length; one theorem, no `Env`/`Mem`/`Layout`/fuel in
  the statement beyond the fuel bound every entry takes;
- `removeInv` / `removeInv_entry`: the loop invariant in ideal
  vocabulary and its establishment at the `(0, 0)` seed
  (maintenance is `removeFwd_prefix`, never a copy);
- `vecRemove_prelude_triple`: the `(w, r) := (0, 0)` prelude
  as a Hoare triple over `cursorAt` assertions;
- `caller_remove_prefix_length`: a caller-side consequence
  proved using only the contract plus the `TwoCursor` pack.

Nothing here changes existing statements: the facade delegates
to `evalProgFunc_vecRemove_spec` with the memory/value
agreement (`memTransferProg_vecRemove_ok`) rewritten in.
-/
import Circe.Transfer.VecRemove
import Circe.Specs
import Circe.Lemmas.TwoCursor
import Circe.Hoare.Vec
import Circe.Contracts.Tactics

/-- Loop invariant in ideal vocabulary: cursors in range, the
    compacted prefix is the filter of the scanned prefix,
    length preserved. Maintenance across keep/drop steps is
    `removeFwd_prefix`; establishment at the seed is
    `removeInv_entry` below. -/
def removeInv (l₀ : List (BitVec 32)) (x : BitVec 32) (w r : Nat)
    (l : List (BitVec 32)) : Prop :=
  w ≤ r ∧ r ≤ l₀.length ∧
    l.take w = (l₀.take r).filter (fun y => (y != x)) ∧
    l.length = l₀.length

/-- The `(0, 0)` seed establishes the invariant on any input:
    the empty prefix is the filter of the empty scan. -/
theorem removeInv_entry (l₀ : List (BitVec 32)) (x : BitVec 32) :
    removeInv l₀ x 0 0 l₀ := by
  refine ⟨Nat.le_refl _, Nat.zero_le _, ?_, rfl⟩
  simp

/-- Stable contract: on sufficient fuel the memory run returns
    the survivor count, bounded by the input length. This is
    the only theorem callers need — it bundles the value spec
    (`evalProgFunc_vecRemove_spec`) with the memory/value
    agreement (`memTransferProg_vecRemove_ok`). -/
theorem vec_remove_contract (F : Nat) (l : List (BitVec 32))
    (x : BitVec 32)
    (hl64 : l.length < 2 ^ 64)
    (hF : l.length ≤ F)
    (hread : ∀ p, p < l.length → ∃ y, l[p]? = some y) :
    ∃ w', memEvalProgFunc vecRemoveProg F vecRemoveFunc
      [.stdVecVal l, .i32 x] = .ok (.u64 (BitVec.ofNat 64 w')) ∧
      w' = (l.filter (fun y => (y != x))).length ∧ w' ≤ l.length := by
  obtain ⟨w', heval, hlen, hle⟩ :=
    evalProgFunc_vecRemove_spec F l x hl64 hF hread
  have htrans := memTransferProg_vecRemove_ok F l x hl64 hF hread
    (oracleNoalias_vecRemove l x)
  refine ⟨w', by rw [htrans]; exact heval, hlen, hle⟩

/-- The `(w, r) := (0, 0)` prelude as a Hoare triple: both
    cursors hold `0`, memory and layout untouched. -/
theorem vecRemove_prelude_triple (ρ : Env) (m : Mem) (π : Layout) :
    HTripleProg vecRemoveProg (fun st => st = (ρ, m, π))
      (.seq (.let_ "w" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
        (.let_ "r" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0)))))
      (fun st o => o = .fellThrough ∧ cursorAt "w" 0 st ∧
        cursorAt "r" 0 st ∧ st.2.1 = m ∧ st.2.2 = π) := by
  intro F
  have h0N : (BitVec.ofNat 64 0).toNat = 0 := by decide
  have litW : evalExpr (.lit (.u64 (BitVec.ofNat 64 0))) ρ =
      .ok (.u64 (BitVec.ofNat 64 0)) := by simp [evalExpr, litVal]
  have hlitWM : memEvalExpr (.lit (.u64 (BitVec.ofNat 64 0))) ρ m π =
      evalExpr (.lit (.u64 (BitVec.ofNat 64 0))) ρ :=
    memEvalExpr_lit _ _ _ _
  have hletW : memEvalProgStmt vecRemoveProg F
      (.let_ "w" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0)))) ρ m π =
      .ok ((envExtend ρ "w" (.u64 (BitVec.ofNat 64 0)), m, π),
        .fellThrough) := by
    cir_mem_let (hlitWM, litW)
  have litR : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
      (envExtend ρ "w" (.u64 (BitVec.ofNat 64 0))) =
      .ok (.u64 (BitVec.ofNat 64 0)) := by simp [evalExpr, litVal]
  have hlitRM : memEvalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
      (envExtend ρ "w" (.u64 (BitVec.ofNat 64 0))) m π =
      evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
        (envExtend ρ "w" (.u64 (BitVec.ofNat 64 0))) :=
    memEvalExpr_lit _ _ _ _
  have hletR : memEvalProgStmt vecRemoveProg F
      (.let_ "r" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
      (envExtend ρ "w" (.u64 (BitVec.ofNat 64 0))) m π =
      .ok ((envExtend (envExtend ρ "w" (.u64 (BitVec.ofNat 64 0)))
        "r" (.u64 (BitVec.ofNat 64 0)), m, π),
        .fellThrough) := by
    cir_mem_let (hlitRM, litR)
  have hW1 : cursorAt "w" 0
      (envExtend ρ "w" (.u64 (BitVec.ofNat 64 0)), m, π) := by
    have hlookup : envLookup
        (envExtend ρ "w" (.u64 (BitVec.ofNat 64 0))) "w" =
        some (.u64 (BitVec.ofNat 64 0)) := by cir_lookup
    exact cursorAt_of "w" 0 _ _ _ _ hlookup h0N
  intro ρ₀ m₀ π₀ hP
  obtain ⟨rfl, rfl, rfl⟩ := hP
  have hseq := memEvalProgStmt_seq_fallthrough vecRemoveProg F
    (.let_ "w" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
    (.let_ "r" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
    ρ m π _ _ _ hletW
  rw [hseq, hletR]
  have hW2 : cursorAt "w" 0
      (envExtend (envExtend ρ "w" (.u64 (BitVec.ofNat 64 0)))
        "r" (.u64 (BitVec.ofNat 64 0)), m, π) := by
    obtain ⟨b, hb, hbn⟩ := hW1
    have hmiss : envLookup
        (envExtend (envExtend ρ "w" (.u64 (BitVec.ofNat 64 0)))
          "r" (.u64 (BitVec.ofNat 64 0))) "w" =
        envLookup (envExtend ρ "w" (.u64 (BitVec.ofNat 64 0))) "w" :=
      envExtend_miss _ _ _ _
        (show ("w" : String) ≠ "r" by decide)
    exact ⟨b, by rw [hmiss]; exact hb, hbn⟩
  have hR2 : cursorAt "r" 0
      (envExtend (envExtend ρ "w" (.u64 (BitVec.ofNat 64 0)))
        "r" (.u64 (BitVec.ofNat 64 0)), m, π) := by
    have hlookup : envLookup
        (envExtend (envExtend ρ "w" (.u64 (BitVec.ofNat 64 0)))
          "r" (.u64 (BitVec.ofNat 64 0))) "r" =
        some (.u64 (BitVec.ofNat 64 0)) := by cir_lookup
    exact cursorAt_of "r" 0 _ _ _ _ hlookup h0N
  exact ⟨_, _, _, _, rfl, rfl, hW2, hR2, rfl, rfl⟩

/-- Caller-side consequence, proved using only the contract
    plus the `TwoCursor` pack: truncating the filtered input to
    the returned count yields a prefix of exactly that length.
    No evaluator, memory, or fuel facts appear — the larger
    proof plugs the contract in and reasons about lists. -/
theorem caller_remove_prefix_length (F : Nat) (l : List (BitVec 32))
    (x : BitVec 32)
    (hl64 : l.length < 2 ^ 64)
    (hF : l.length ≤ F)
    (hread : ∀ p, p < l.length → ∃ y, l[p]? = some y) :
    ∃ w', memEvalProgFunc vecRemoveProg F vecRemoveFunc
      [.stdVecVal l, .i32 x] = .ok (.u64 (BitVec.ofNat 64 w')) ∧
      ((l.filter (fun y => (y != x))).take w').length = w' := by
  obtain ⟨w', heval, hlen, hle⟩ :=
    vec_remove_contract F l x hl64 hF hread
  refine ⟨w', heval, ?_⟩
  rw [hlen]
  exact take_length_of_le _ _ (Nat.le_refl _)
