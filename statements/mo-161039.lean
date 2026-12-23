import Mathlib

/-! Source: https://mathoverflow.net/questions/161039 -/

namespace OMA.S_mo_161039

open MeasureTheory Set Metric
open scoped ENNReal

/-- Euclidean Gaussian density with mean μ and covariance v times the identity. -/
noncomputable def gaussianDensity {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) (v : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.rpow (2 * Real.pi * v) (-(d : ℝ) / 2) *
    Real.exp (-‖x - μ‖^2 / (2 * v)))

/-- The direction of an isotropic Gaussian with arbitrary mean has spherical density obtained by integrating the translated Gaussian density along each positive ray. -/
theorem main : ∀ (d : ℕ) (μ : EuclideanSpace ℝ (Fin (d + 1))) (v : ℝ), 0 < v →
  ∀ h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ≥0∞, Measurable h →
    (∫⁻ x, h (‖x‖⁻¹ • x) ∂(volume.withDensity (gaussianDensity μ v))) =
      ∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        h u.val * (∫⁻ r in Ioi (0 : ℝ),
          gaussianDensity μ v (r • u.val) * ENNReal.ofReal (r ^ d))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere := by sorry

end OMA.S_mo_161039
