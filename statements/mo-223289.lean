import Mathlib

namespace OMA.S_mo_223289

open MeasureTheory Real

noncomputable def completeEllipticK (k : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(π / 2), (Real.sqrt (1 - k ^ 2 * (Real.sin t) ^ 2))⁻¹

noncomputable def circleDistancePDF (r L x : ℝ) : ℝ :=
  if |x - L| < 2 * r ∧ 2 * r < x + L then
    (Real.sqrt x / (π ^ 2 * r * Real.sqrt L)) *
      completeEllipticK ((x + L) * Real.sqrt (4 * r ^ 2 - (x - L) ^ 2) /
        (4 * r * Real.sqrt (L * x)))
  else if L < 2 * r ∧ 0 < x ∧ x < 2 * r - L then
    (4 * x / (π ^ 2 * (x + L) * Real.sqrt (4 * r ^ 2 - (x - L) ^ 2))) *
      completeEllipticK (4 * r * Real.sqrt (L * x) /
        ((x + L) * Real.sqrt (4 * r ^ 2 - (x - L) ^ 2)))
  else 0

noncomputable def circleUniformMeasure : Measure ℝ :=
  (ENNReal.ofReal (2 * π))⁻¹ • volume.restrict (Set.Ioc 0 (2 * π))

theorem main : ∀ (a b : EuclideanSpace ℝ (Fin 2)), a ≠ b → ∀ (r : ℝ), 0 < r →
    ∀ (s : Set ℝ), MeasurableSet s →
    (circleUniformMeasure.prod circleUniformMeasure)
        {p : ℝ × ℝ |
          dist (a + WithLp.toLp 2 ![r * Real.cos p.1, r * Real.sin p.1])
               (b + WithLp.toLp 2 ![r * Real.cos p.2, r * Real.sin p.2]) ∈ s} =
      ∫⁻ x in s, ENNReal.ofReal (circleDistancePDF r (dist a b) x) := by
  sorry

end OMA.S_mo_223289
