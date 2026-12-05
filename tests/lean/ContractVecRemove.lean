-- Contract-facade regression test (milestone G, G2): the `vec_remove`
-- facade contract instantiates on concrete data, the invariant entry
-- composes, and the caller-side demo closes. Run from the repo root
-- via the driver (`lake exe circe-test` runs `ContractVecRemove.main`).
import Circe.Contracts.VecRemove

namespace ContractVecRemove

/-- Contract on concrete data: removing `2` from `[3, 1, 2, 2]`
    returns `2`, the survivor count. -/
example : ∃ w', memEvalProgFunc vecRemoveProg 5 vecRemoveFunc
    [.stdVecVal ([3, 1, 2, 2] : List (BitVec 32)),
      .i32 (2 : BitVec 32)] =
    .ok (.u64 (BitVec.ofNat 64 w')) ∧
    w' = (([3, 1, 2, 2] : List (BitVec 32)).filter
      (fun y => (y != 2))).length ∧
    w' ≤ ([3, 1, 2, 2] : List (BitVec 32)).length :=
  vec_remove_contract 5 [3, 1, 2, 2] 2
    (by decide) (by decide)
    (fun p hp => ⟨_, List.getElem?_eq_getElem hp⟩)

/-- Invariant entry composes on any input. -/
example (l₀ : List (BitVec 32)) (x : BitVec 32) :
    removeInv l₀ x 0 0 l₀ :=
  removeInv_entry l₀ x

/-- Caller demo on concrete data: the survivor prefix has exactly
    the returned length. -/
example : ∃ w', memEvalProgFunc vecRemoveProg 5 vecRemoveFunc
    [.stdVecVal ([3, 1, 2, 2] : List (BitVec 32)),
      .i32 (2 : BitVec 32)] =
    .ok (.u64 (BitVec.ofNat 64 w')) ∧
    ((([3, 1, 2, 2] : List (BitVec 32)).filter
      (fun y => (y != 2))).take w').length = w' :=
  caller_remove_prefix_length 5 [3, 1, 2, 2] 2
    (by decide) (by decide)
    (fun p hp => ⟨_, List.getElem?_eq_getElem hp⟩)

def checkPack : IO Nat := do
  let mut n := 0
  let l : List (BitVec 32) := [3, 1, 2, 2]
  let survivors := l.filter (fun y => (y != 2))
  if survivors != [3, 1] then
    throw (IO.userError "contract-vecremove: filter mismatch")
  IO.println "PASS contract-vecremove filter [concrete]"
  n := n + 1
  if survivors.length != 2 then
    throw (IO.userError "contract-vecremove: survivor count mismatch")
  IO.println "PASS contract-vecremove survivor-count [concrete]"
  n := n + 1
  if (survivors.take 2).length != 2 then
    throw (IO.userError "contract-vecremove: take length mismatch")
  IO.println "PASS contract-vecremove take-length [concrete]"
  n := n + 1
  pure n

def main : IO Unit := do
  let c ← checkPack
  IO.println s!"CONTRACTVECREMOVE-OK passed={c}"

end ContractVecRemove
