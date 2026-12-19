import Mathlib

/-!
# Orthogonal embeddings of graphs in R^3: forbidden K_{2,3} and the Moebius ladders
Source: https://mathoverflow.net/questions/324944

The asker defines an orthogonal embedding of a finite simple graph in R^3 as an embedding in
which every edge is parallel to a coordinate axis (edges are straight segments, two edges
meeting only in a shared vertex), and asks for good necessary or sufficient conditions on
(cubic) graphs, e.g. forbidden subgraphs.  Below, `IsOrthEmbedding G f` says exactly this:
`f` is injective on vertices, each edge joins two points differing in exactly one coordinate,
and two distinct edges have segments meeting only at the image of a common endpoint.

Claim, two necessary conditions for a graph to have an orthogonal embedding in R^3:
1. (forbidden subgraph) no two distinct vertices have three common neighbours, i.e. K_{2,3}
   (hence K_{3,3}) is a forbidden subgraph; this holds for every graph, finite or not.
2. (an infinite family of cubic obstructions) for every k >= 2 the Moebius ladder on 2k
   vertices (the cycle Z/2k together with the k diagonals i ~ i+k) has no orthogonal
   embedding; for k = 3 this is K_{3,3}, for k >= 4 these are triangle-free cubic graphs of
   girth 4 that are not covered by the K_{2,3} condition.
-/

namespace OMA.S_mo_324944

/-- `f` is an orthogonal (axis-parallel, straight-line) embedding of the graph `G` in R^3. -/
def IsOrthEmbedding {V : Type} (G : SimpleGraph V) (f : V → Fin 3 → ℝ) : Prop :=
  Function.Injective f ∧
  (∀ u v, G.Adj u v → ∃ i : Fin 3, ∀ j, j ≠ i → f u j = f v j) ∧
  (∀ u v u' v', G.Adj u v → G.Adj u' v' → s(u, v) ≠ s(u', v') →
    ∀ x ∈ segment ℝ (f u) (f v) ∩ segment ℝ (f u') (f v'),
      ∃ w, (w = u ∨ w = v) ∧ (w = u' ∨ w = v') ∧ x = f w)

/-- The Moebius ladder on `2k` vertices: the cycle on `Z/2k` plus the `k` long diagonals
`i ~ i + k`. -/
def mobiusLadder (k : ℕ) : SimpleGraph (ZMod (2 * k)) :=
  SimpleGraph.fromRel fun i j => j = i + 1 ∨ j = i + (k : ZMod (2 * k))

theorem main :
    (∀ (V : Type) (G : SimpleGraph V) (f : V → Fin 3 → ℝ), IsOrthEmbedding G f →
      ∀ p q : V, p ≠ q → ∀ a b c : V, a ≠ b → a ≠ c → b ≠ c →
        G.Adj p a → G.Adj p b → G.Adj p c → G.Adj q a → G.Adj q b → G.Adj q c → False) ∧
    (∀ k : ℕ, 2 ≤ k → ∀ f : ZMod (2 * k) → Fin 3 → ℝ, ¬ IsOrthEmbedding (mobiusLadder k) f) := by
  sorry

end OMA.S_mo_324944
