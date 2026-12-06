-- Contract-facade regression test: the Bellman-Ford round kernel
-- labels a two-vertex edge after two rounds, leaves an isolated
-- vertex at `none`, and the facade prices the attaining `DPath`
-- with its optimality certificate. Run from the repo root via the
-- driver (`lake exe circe-test` runs `ContractVecBellmanFord.main`).
import Circe.Contracts.VecBellmanFord

namespace ContractVecBellmanFord

open BFKernel DijkstraKernel

/-- Single edge `0 → 1` of weight `5`; vertex `2` isolated. -/
def w01 : Nat → Nat → Nat := fun a b => if a = 0 ∧ b = 1 then 5 else 0

/-- Only the `0 → 1` edge is real, and it stays inside `3` vertices. -/
theorem hwR01 : ∀ a b, w01 a b ≠ 0 → a < 3 ∧ b < 3 := by
  intro a b h
  have hc : a = 0 ∧ b = 1 := by
    by_cases hc : a = 0 ∧ b = 1
    · exact hc
    · simp [w01, hc] at h
  obtain ⟨rfl, rfl⟩ := hc
  exact ⟨by decide, by decide⟩

/-- After two rounds the edge target labels `5`. -/
example : bfRounds w01 3 0 2 1 = some 5 := rfl

/-- The isolated vertex stays `none`. -/
example : bfRounds w01 3 0 2 2 = none := rfl

/-- The facade prices the attaining path and certifies optimality. -/
example : ∃ p : DPath w01 0 1, p.cost = 5 ∧
    ∀ fw, fw.head? = some 0 → fw.getLast? = some 1 → fw.length ≤ 3 + 1 →
      IsChain w01 fw → 5 ≤ chainCost w01 fw :=
  bf_facade w01 3 0 1 hwR01 5 rfl

/-- No short chain reaches the isolated vertex. -/
example : ∀ fw : List Nat, fw.head? = some 0 → fw.getLast? = some 2 →
    fw.length ≤ 3 + 1 → IsChain w01 fw → False :=
  (bf_kernel w01 3 0 hwR01 2).2 rfl

def checkPack : IO Nat := do
  let mut n := 0
  if bfRounds w01 3 0 2 1 != some 5 then
    throw (IO.userError "contract-vecbellmanford: label mismatch")
  IO.println "PASS contract-vecbellmanford label [concrete]"
  n := n + 1
  if bfRounds w01 3 0 2 2 != none then
    throw (IO.userError "contract-vecbellmanford: isolated vertex labeled")
  IO.println "PASS contract-vecbellmanford isolated-none [concrete]"
  n := n + 1
  pure n

def main : IO Unit := do
  let c ← checkPack
  IO.println s!"CONTRACTVECBELLMANFORD-OK passed={c}"

end ContractVecBellmanFord
