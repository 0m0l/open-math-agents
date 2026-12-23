import Mathlib

/-!
# Logarithmic reachability labels for planar digraphs

Source: https://arxiv.org/html/2206.06942v3#S2, Problem C
Credit: @leyanpan

The decoder is fixed across all graph sizes and receives just the two binary labels.
The labeling may depend on the digraph. Reachability includes paths of length zero.
We use the straight-line characterization of planarity for the finite simple graph
underlying the digraph (Fáry's theorem). Loops and parallel arcs do not affect reachability.
For positive n, the bound C * (Nat.log2 n + 1) expresses O(log n), including the one-vertex case.
-/

namespace OMA.S_arxiv_2206_06942

/-- Planarity of the underlying undirected graph of a finite digraph. -/
def IsPlanar {n : ℕ} (arcs : Fin n → Fin n → Prop) : Prop :=
  let G := SimpleGraph.fromRel arcs
  ∃ p : Fin n → ℝ × ℝ, Function.Injective p ∧
    (∀ u v w, G.Adj u v → w ≠ u → w ≠ v → p w ∉ segment ℝ (p u) (p v)) ∧
    ∀ u v x y, G.Adj u v → G.Adj x y → s(u, v) ≠ s(x, y) →
      Disjoint (openSegment ℝ (p u) (p v)) (openSegment ℝ (p x) (p y))

/-- The affirmative answer to Problem C of Blake, Micek and Trotter. -/
theorem main :
    ∃ (C : ℕ) (decode : List Bool → List Bool → Bool),
      ∀ (n : ℕ), 0 < n → ∀ (arcs : Fin n → Fin n → Prop), IsPlanar arcs →
        ∃ label : Fin n → List Bool,
          (∀ v, (label v).length ≤ C * (Nat.log2 n + 1)) ∧
          ∀ u v, decode (label u) (label v) = true ↔ Relation.ReflTransGen arcs u v := by
  sorry

end OMA.S_arxiv_2206_06942
