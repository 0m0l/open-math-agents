import Mathlib

/-!
# Damped high-frequency energy bound

Milena Stanislavova and Atanas G. Stefanov, *Asymptotic attraction with algebraic
rates toward fronts of dispersive-diffusive Burgers equations*, equation (4.7).
https://arxiv.org/abs/2504.17745

The high and low functions represent the two nonnegative Fourier energies.
When the derivative of the total energy is bounded by minus the damping rate
times the high-frequency energy, the high-frequency energy is bounded by the
decayed initial total and the exponentially weighted low-frequency contribution.
The latter contribution is bounded by the supremum of the low-frequency energy.
-/

namespace OMA.S_arxiv_2504_17745

open Set MeasureTheory

theorem main : ∀ (low high : ℝ → ℝ) (c t : ℝ), 0 < c → 0 < t →
    ContinuousOn low (Icc 0 t) → ContinuousOn high (Icc 0 t) →
    (∀ s ∈ Icc 0 t, 0 ≤ low s) →
    (∀ s ∈ Ioo 0 t, DifferentiableAt ℝ (fun u => low u + high u) s) →
    (∀ s ∈ Ioo 0 t, deriv (fun u => low u + high u) s ≤ -c * high s) →
    high t ≤ (low 0 + high 0) * Real.exp (-(c * t)) +
      c * (∫ s in 0..t, Real.exp (c * (s - t)) * low s) ∧
    (low 0 + high 0) * Real.exp (-(c * t)) +
      c * (∫ s in 0..t, Real.exp (c * (s - t)) * low s) ≤
      (low 0 + high 0) * Real.exp (-(c * t)) + sSup (low '' Ioo 0 t) := by
  sorry

end OMA.S_arxiv_2504_17745
