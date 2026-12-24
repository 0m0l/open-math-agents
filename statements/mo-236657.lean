import Mathlib

/-!
# Regularity for a bipartite graph
Source: https://mathoverflow.net/questions/236657

The question asks whether one can keep every high-degree vertex while limiting the number
of vertices at each lower degree threshold in a single subgraph. The answer is yes, with
h = 2d + 20. Both parts have 2^n vertices. Degrees in the hypotheses refer to G and
degrees in the distribution bound refer to G₁. The factors n^d and n^(2d + 20) write
the base-two logarithmic shifts of the question as powers. The asymptotic claim uses
n ≥ 2. The degree hypothesis alone suffices, so the conclusion applies for every constant
in the lower bound on the number of edges. The source has no posted proof.
-/

namespace OMA.S_mo_236657

open Classical

abbrev Vertices (n : ℕ) := Fin (2 ^ n) ⊕ Fin (2 ^ n)

theorem main : ∀ (d : ℝ), 0 < d →
    ∃ h : ℝ, ∀ (n : ℕ), 2 ≤ n → ∀ (t : ℝ) (G : SimpleGraph (Vertices n)),
      (∀ i j : Fin (2 ^ n),
        ¬ G.Adj (Sum.inl i) (Sum.inl j) ∧ ¬ G.Adj (Sum.inr i) (Sum.inr j)) →
      (∀ v, (G.degree v : ℝ) ≤ (2 : ℝ) ^ t) →
      ∃ G₁ : G.Subgraph,
        (∀ v, (2 : ℝ) ^ t / (n : ℝ) ^ d ≤ (G.degree v : ℝ) → v ∈ G₁.verts) ∧
        ∀ s : ℝ, s < t →
          ((Finset.univ.filter fun v : Vertices n =>
            v ∈ G₁.verts ∧ (G₁.degree v : ℝ) ≤ (2 : ℝ) ^ (t - s)).card : ℝ) ≤
              (2 : ℝ) ^ ((n : ℝ) - s) * (n : ℝ) ^ h := by
  sorry

end OMA.S_mo_236657
