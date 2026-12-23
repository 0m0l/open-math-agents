import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.BigOperators

/-!
# Orders and cut-vertex counts of graph blocks

Source: https://mathoverflow.net/questions/265658
Credit: @SantaDemolisher

The source welcomes an answer to either of two questions. This is a
numerical characterization for the first. We use connected simple graphs,
as required by the source's identity n = 1 + ∑ (nᵢ−1). A bridge is a
two-vertex block, as in the source's example.

For multiple blocks, their degrees in the bipartite block-cut tree are
tᵢ. The tree then has c = 1 + ∑ (tᵢ−1) cut vertices, each of degree at
least two, hence c ≤ k−1. Conversely choose c positive degrees ≥ 2
summing to k+c−1. Together with the tᵢ these are bipartite tree
degrees; fill out each block to a clique on nᵢ vertices.
-/

namespace OMA.S_mo_265658

def unsplit {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) : Prop :=
  (G.induce (s : Set (Fin n))).Connected ∧
    ∀ v ∈ s, (G.induce (s.erase v : Set (Fin n))).Preconnected

def isBlock {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) : Prop :=
  unsplit G s ∧ ∀ u : Finset (Fin n), s ⊆ u → unsplit G u → u = s

def cutVertex {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : Prop :=
  ¬ (G.induce ({v}ᶜ : Set (Fin n))).Preconnected

noncomputable def cutsIn {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) : ℕ := by
  classical
  exact (s.filter (cutVertex G)).card

def realized (n k : ℕ) (size cuts : Fin k → ℕ) : Prop :=
  ∃ (G : SimpleGraph (Fin n)) (B : Fin k → Finset (Fin n)),
    G.Connected ∧ Function.Injective B ∧
    (∀ s, isBlock G s ↔ ∃ i, B i = s) ∧
    ∀ i, (B i).card = size i ∧ cutsIn G (B i) = cuts i

theorem main : ∀ n k : ℕ, 0 < n → 0 < k → ∀ size cuts : Fin k → ℕ,
    realized n k size cuts ↔
      n = 1 + ∑ i, (size i - 1) ∧
      ((k = 1 ∧ ∀ i, 1 ≤ size i ∧ cuts i = 0) ∨
       (2 ≤ k ∧ (∀ i, 2 ≤ size i ∧ 1 ≤ cuts i ∧ cuts i ≤ size i) ∧
        1 + ∑ i, (cuts i - 1) ≤ k - 1)) := by
  sorry

end OMA.S_mo_265658
