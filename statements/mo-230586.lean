import Mathlib
/-! # Universality for large deviations?
https://mathoverflow.net/questions/230586

Every continuous nonnegative profile on the unit interval with minimum zero is realizable, even with uniform convergence of the normalized log coefficients.
-/
namespace OMA.S_mo_230586
open Filter Set
open scoped Topology BigOperators
theorem main : ∀ I : ℝ → ℝ, ContinuousOn I (Icc 0 1) →
    (∀ x ∈ Icc 0 1, 0 ≤ I x) → (∃ x ∈ Icc 0 1, I x = 0) →
    ∃ p : (n : ℕ) → Fin (n+1) → ℝ,
      (∀ n k, 0 < p n k) ∧ (∀ n, ∑ k, p n k = 1) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k : Fin (n+1),
        |-(Real.log (p n k)) / n - I ((k : ℕ) / (n : ℝ))| < ε := by sorry
end OMA.S_mo_230586
