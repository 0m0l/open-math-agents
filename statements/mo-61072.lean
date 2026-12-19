import Mathlib

namespace OMA.S_mo_61072

theorem main :
    ∀ r : ℕ, 1 ≤ r →
      ∃ h : ℝ → ℂ,
        (∀ θ : ℝ, h (θ + 2 * Real.pi) = h θ) ∧
        ContDiff ℝ (r : WithTop ℕ∞) h ∧
        (∃ H : ℂ → ℂ,
          InnerProductSpace.HarmonicOnNhd H (Metric.ball (0 : ℂ) 1) ∧
          ContinuousOn H (Metric.closedBall (0 : ℂ) 1) ∧
          ∀ θ : ℝ, H (Complex.exp ((θ : ℂ) * Complex.I)) = h θ) ∧
        (∀ H : ℂ → ℂ,
          InnerProductSpace.HarmonicOnNhd H (Metric.ball (0 : ℂ) 1) →
          ContinuousOn H (Metric.closedBall (0 : ℂ) 1) →
          (∀ θ : ℝ, H (Complex.exp ((θ : ℂ) * Complex.I)) = h θ) →
          ¬ ∃ (U : Set ℂ) (H_ext : ℂ → ℂ),
            IsOpen U ∧
            Metric.closedBall (0 : ℂ) 1 ⊆ U ∧
            ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H_ext U ∧
            Set.EqOn H_ext H (Metric.closedBall (0 : ℂ) 1)) := by
  sorry

end OMA.S_mo_61072
