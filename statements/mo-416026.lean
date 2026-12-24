import Mathlib

/-!
# Classification of entire maps with conformal derivative in dimension at least three

This states the classification proposed in the discussion for continuously
differentiable maps, a regularity assumption allowed by the question.
[MathOverflow question 416026](https://mathoverflow.net/questions/416026)

The spaces are Euclidean. A special orthogonal transformation is a real linear
isometry of determinant one. The derivative may be any real scalar multiple of
such an isometry, including zero. The claimed global form is a translation plus a
fixed scalar multiple of a special orthogonal transformation. Zero scalar gives
the constant maps. The dimension restriction is the one in the classification
under discussion.
-/

namespace OMA.S_mo_416026

abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem main : ∀ (n : ℕ), 3 ≤ n → ∀ f : Euclidean n → Euclidean n,
    ContDiff ℝ 1 f →
    (∀ x, ∃ (scale : ℝ) (rotation : Euclidean n ≃ₗᵢ[ℝ] Euclidean n),
      LinearMap.det rotation.toLinearEquiv.toLinearMap = 1 ∧
        HasFDerivAt f (scale • rotation.toContinuousLinearEquiv.toContinuousLinearMap) x) →
    ∃ (offset : Euclidean n) (scale : ℝ) (rotation : Euclidean n ≃ₗᵢ[ℝ] Euclidean n),
      LinearMap.det rotation.toLinearEquiv.toLinearMap = 1 ∧
        ∀ x, f x = offset + scale • rotation x := by
  sorry

end OMA.S_mo_416026
