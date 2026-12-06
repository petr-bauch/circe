-- Contract-facade regression test (milestone R, R3): the
-- Dijkstra walk exits at `src` with no writes, the in-place reversal
-- swaps a two-cell prefix, a two-vertex forward chain bridges to a
-- `DPath` of exactly its cost, and the facade caller closes over a
-- trivially optimal singleton. Run from the repo root via the driver
-- (`lake exe circe-test` runs `ContractVecDijkstra.main`).
import Circe.Contracts.VecDijkstra.Path

namespace ContractVecDijkstra

open DijkstraKernel

/-- A walk that starts at `src` exits immediately with no writes. -/
example : dijkstraWalkFwd 0 ([] : List (BitVec 32)) []
    0 (BitVec.ofNat 64 7) (BitVec.ofNat 64 7) =
    .ok ([], 0, BitVec.ofNat 64 7) := rfl

/-- The exit is at `src`, via the facade's walk-exit lemma. -/
example : (BitVec.ofNat 64 7) = (BitVec.ofNat 64 7) :=
  dijkstraWalkFwd_cur_src 0 ([] : List (BitVec 32)) []
    0 (BitVec.ofNat 64 7) (BitVec.ofNat 64 7) [] 0 (BitVec.ofNat 64 7) rfl

/-- A two-cell reversal swaps in place. -/
example : dijkstraReverseFwd 1
    [(BitVec.ofNat 32 7), (BitVec.ofNat 32 9)]
    (BitVec.ofNat 64 2) (BitVec.ofNat 64 0) =
    .ok ([(BitVec.ofNat 32 9), (BitVec.ofNat 32 7)], BitVec.ofNat 64 1) := rfl

/-- The two-vertex chain is a chain of cost `5`. -/
def w01 : Nat → Nat → Nat := fun a b => if a = 0 ∧ b = 1 then 5 else 0

theorem chain01 : IsChain w01 [0, 1] := by
  refine IsChain.cons ?_ (IsChain.nil 1)
  decide

theorem cost01 : chainCost w01 [0, 1] = 5 := by decide

/-- The chain bridges to an attaining `DPath`. -/
example : ∃ p : DPath w01 0 1, p.cost = 5 := by
  have hhead : ([0, 1] : List Nat).head? = some 0 := rfl
  have hlast : ([0, 1] : List Nat).getLast? = some 1 := rfl
  exact dpath_of_chain w01 [0, 1] 0 1 5 hhead hlast chain01 cost01

/-- Caller close: on a trivially optimal singleton the facade's caller
    layer returns the attaining path. -/
example : ∃ p : DPath (fun _ _ => 0) 0 0, p.cost = 0 ∧ p.cost ≤ 0 := by
  have hchain : IsChain (fun _ _ : Nat => 0) [0] := IsChain.nil 0
  have hcost : chainCost (fun _ _ : Nat => 0) [0] = 0 := rfl
  have hhead : ([0] : List Nat).head? = some 0 := rfl
  have hlast : ([0] : List Nat).getLast? = some 0 := rfl
  exact caller_dijkstra_fw_optimal _ [0] 0 0 0 hhead hlast hchain hcost
    (fun _ => Nat.zero_le _)

def checkPack : IO Nat := do
  let mut n := 0
  -- Walk from `dst = src` writes nothing and ends at `src`.
  match dijkstraWalkFwd 7 ([] : List (BitVec 32)) [] 0
      (BitVec.ofNat 64 4) (BitVec.ofNat 64 4) with
  | .ok (_, _, c) =>
    if c != BitVec.ofNat 64 4 then
      throw (IO.userError "contract-vecdijkstra: walk exit mismatch")
    IO.println "PASS contract-vecdijkstra walk-exit [concrete]"
    n := n + 1
  | .error _ =>
    throw (IO.userError "contract-vecdijkstra: walk unexpectedly failed")
  -- Reversing `[7, 9]` yields `[9, 7]`.
  match dijkstraReverseFwd 5 [(BitVec.ofNat 32 7), (BitVec.ofNat 32 9)]
      (BitVec.ofNat 64 2) (BitVec.ofNat 64 0) with
  | .ok (l, _) =>
    if l != [(BitVec.ofNat 32 9), (BitVec.ofNat 32 7)] then
      throw (IO.userError "contract-vecdijkstra: reverse mismatch")
    IO.println "PASS contract-vecdijkstra reverse-swap [concrete]"
    n := n + 1
  | .error _ =>
    throw (IO.userError "contract-vecdijkstra: reverse unexpectedly failed")
  -- The two-vertex chain has cost `5`.
  if chainCost w01 [0, 1] != 5 then
    throw (IO.userError "contract-vecdijkstra: chain cost mismatch")
  IO.println "PASS contract-vecdijkstra chain-cost [concrete]"
  n := n + 1
  pure n

def main : IO Unit := do
  let c ← checkPack
  IO.println s!"CONTRACTVECDIJKSTRA-OK passed={c}"

end ContractVecDijkstra
