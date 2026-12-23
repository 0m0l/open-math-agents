import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Approximating disk maps into a hyperplane by embeddings

MathOverflow question 474604
https://mathoverflow.net/questions/474604
Credit: @deepqntm
-/

namespace OMA.S_mo_474604

/-- Can every continuous map from the closed unit `n`-disk into the standard
coordinate hyperplane of `ℝ^(2n)` be uniformly approximated by topological
embeddings into `ℝ^(2n)`? -/
theorem main :
    ∀ (n : ℕ) (hn : 0 < n),
      let D := ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
      let E := EuclideanSpace ℝ (Fin (2 * n))
      ∀ f : D → E, Continuous f →
        (∀ x, f x ⟨2 * n - 1, by omega⟩ = 0) →
        ∀ ε : ℝ, 0 < ε →
          ∃ g : D → E, Topology.IsEmbedding g ∧ ∀ x, dist (g x) (f x) < ε := by
  sorry

end OMA.S_mo_474604
