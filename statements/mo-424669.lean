import Mathlib

/-!
# The orthogonality measure of the shifted-first-step Jacobi recurrence
Source: https://mathoverflow.net/questions/424669

For `0 < lam < 1`, the monic polynomials with `p_0 = 1`, `p_1 = x` and
`x p_n = p_{n+1} + lam p_n + p_{n-1}` (`n ≥ 1`) are orthonormal for the explicit probability
measure with density `sqrt(4 - (x-lam)^2) / (2 pi (1 + lam x))` on `[lam-2, lam+2]`
(a semicircle law reweighted by `1/(1+lam x)`). This answers the question: the measure is
explicit, absolutely continuous, in particular non-atomic (no atoms at all).
-/

namespace OMA.S_mo_424669

open MeasureTheory

theorem main : ∀ (lam : ℝ), 0 < lam → lam < 1 → ∀ (p : ℕ → ℝ → ℝ),
    (∀ x, p 0 x = 1) → (∀ x, p 1 x = x) →
    (∀ n x, x * p (n + 1) x = p (n + 2) x + lam * p (n + 1) x + p n x) →
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      μ = volume.withDensity
        (fun x => ENNReal.ofReal (Real.sqrt (4 - (x - lam) ^ 2) / (2 * Real.pi * (1 + lam * x)))) ∧
      (∀ x, μ {x} = 0) ∧
      (∀ n m, Integrable (fun x => p n x * p m x) μ) ∧
      (∀ n m, ∫ x, p n x * p m x ∂μ = if n = m then 1 else 0) := by
  sorry

end OMA.S_mo_424669
