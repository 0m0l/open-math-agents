import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

open scoped Gradient InnerProductSpace ContDiff

namespace OMA.S_arxiv_2207_10072

/-- Sadykov and Trunov, Lemma 14, in Euclidean coordinates. Rothe's H
gives a smooth, nonvanishing field tangent to the punctured critical level.
On the sphere its positive inner product with the radial vector expresses
that it points out of the ball within the level hypersurface. -/
theorem main : ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (x₀ : E) (U : Set E),
    IsOpen U → x₀ ∈ U → ContDiffOn ℝ ∞ f U → ∇ f x₀ = 0 →
    (∀ x ∈ U, x ≠ x₀ → ∇ f x ≠ 0) →
    (∀ x ∈ U, f x = f x₀ → x ≠ x₀ → LinearIndependent ℝ ![x - x₀, ∇ f x]) →
    ∃ r > 0, Metric.closedBall x₀ r ⊆ U ∧
      ∃ v : E → E,
        ContDiffOn ℝ ∞ v {x ∈ Metric.closedBall x₀ r | f x = f x₀ ∧ x ≠ x₀} ∧
          ∀ x ∈ Metric.closedBall x₀ r, f x = f x₀ → x ≠ x₀ →
            fderiv ℝ f x (v x) = 0 ∧ 0 < ⟪x - x₀, v x⟫_ℝ ∧
            (∀ w : E, fderiv ℝ f x w = 0 → ⟪x - x₀, w⟫_ℝ = 0 → ⟪v x, w⟫_ℝ = 0) := by
  sorry

end OMA.S_arxiv_2207_10072
