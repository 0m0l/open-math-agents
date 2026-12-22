import Mathlib

namespace OMA.S_mo_281354

noncomputable def laplacian {N : ℕ} (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ i : Fin N,
    fderiv ℝ (fun z => fderiv ℝ φ z (EuclideanSpace.single i 1)) y
      (EuclideanSpace.single i 1)

theorem main :
    ∀ (N : ℕ), 2 ≤ N →
    ∀ (x₀ : EuclideanSpace ℝ (Fin N)) (ρ : ℝ), 0 < ρ →
    ∀ (f : EuclideanSpace ℝ (Fin N) → ℝ) (M : ℝ), 0 < M →
      (∀ x ∈ Metric.ball x₀ ρ,
        ∀ (R r : ℝ), 0 < r → r < R →
        Metric.closedBall x R ⊆ Metric.ball x₀ ρ →
        ∀ (φ : EuclideanSpace ℝ (Fin N) → ℝ),
          ContDiff ℝ (⊤ : ℕ∞) φ →
          (∀ y, 0 ≤ φ y ∧ φ y ≤ 1) →
          tsupport φ ⊆ Metric.ball x R →
          (∀ y ∈ Metric.closedBall x r, φ y = 1) →
          |f x| ≤ M * sSup ((fun y => |laplacian φ y|) '' Metric.ball x₀ ρ)) →
      ∀ K ⊆ Metric.ball x₀ ρ, IsCompact K →
        ∃ C : ℝ, ∀ x ∈ K, |f x| ≤ C := by
  sorry

end OMA.S_mo_281354
