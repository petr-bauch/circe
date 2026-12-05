-- Contract-facade regression test (milestone G, G3): the
-- `vec_intersect` facade contract instantiates on concrete
-- sorted singletons, the invariant entry composes, and the
-- caller-side demo closes. Run from the repo root via the
-- driver (`lake exe circe-test` runs
-- `ContractVecIntersect.main`).
import Circe.Contracts.VecIntersect

namespace ContractVecIntersect

/-- Singleton inputs are trivially sorted. -/
theorem sortedSeg_singleton (x : BitVec 32) :
    SortedSeg [x] 0 1 := by
  intro p q hlo hpq hqk a b ha hb
  have hfalse : False := by omega
  exact hfalse.elim

/-- Contract on concrete data: `[5] ∩ [7] = []`, count `0`. -/
example : ∃ w', memEvalProgFunc vecIntersectProg 3 vecIntersectFunc
    [.stdVecVal ([5] : List (BitVec 32)),
      .stdVecVal ([7] : List (BitVec 32)),
      .stdVecVal ([9] : List (BitVec 32))] =
    .ok (.u64 (BitVec.ofNat 64 w')) ∧
    w' = (intersectOracle ([5] : List (BitVec 32))
      ([7] : List (BitVec 32))).length :=
  vec_intersect_contract 3 [5] [7] [9]
    (by decide) (by decide) (by decide) (by decide)
    (sortedSeg_singleton 5) (sortedSeg_singleton 7) (by decide)

/-- Invariant entry composes on the same inputs. -/
example : intersectInv ([5] : List (BitVec 32))
    ([7] : List (BitVec 32)) 0 0 0
    ([9] : List (BitVec 32)) ([9] : List (BitVec 32)) :=
  intersectInv_entry [5] [7] [9] (by decide)

/-- Caller demo on concrete data. -/
example : ∃ w', memEvalProgFunc vecIntersectProg 3 vecIntersectFunc
    [.stdVecVal ([5] : List (BitVec 32)),
      .stdVecVal ([7] : List (BitVec 32)),
      .stdVecVal ([9] : List (BitVec 32))] =
    .ok (.u64 (BitVec.ofNat 64 w')) ∧
    ((intersectOracle ([5] : List (BitVec 32))
      ([7] : List (BitVec 32))).take w').length = w' :=
  caller_intersect_prefix_length 3 [5] [7] [9]
    (by decide) (by decide) (by decide) (by decide)
    (sortedSeg_singleton 5) (sortedSeg_singleton 7) (by decide)

def checkPack : IO Nat := do
  let mut n := 0
  let o := intersectOracle ([5] : List (BitVec 32)) ([7] : List (BitVec 32))
  if o != [] then
    throw (IO.userError "contract-vecintersect: oracle mismatch")
  IO.println "PASS contract-vecintersect oracle [concrete]"
  n := n + 1
  if o.length != 0 then
    throw (IO.userError "contract-vecintersect: oracle length mismatch")
  IO.println "PASS contract-vecintersect oracle-length [concrete]"
  n := n + 1
  if (o.take 0).length != 0 then
    throw (IO.userError "contract-vecintersect: take length mismatch")
  IO.println "PASS contract-vecintersect take-length [concrete]"
  n := n + 1
  pure n

def main : IO Unit := do
  let c ← checkPack
  IO.println s!"CONTRACTVECINTERSECT-OK passed={c}"

end ContractVecIntersect
