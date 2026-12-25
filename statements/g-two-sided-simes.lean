import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Two-sided Gaussian Simes inequality

Source: https://lefttosolve.com/cs/p/g-two-sided-simes
Xianyang Zhang, Exact Simes inequalities for two-sided Gaussian tests,
https://arxiv.org/abs/2611.02513, equation (1.1) and the question following it.
The catalogue asks for the remaining dimensions m ≥ 4.

A positive semidefinite real matrix with unit diagonal is a correlation
matrix. Mathlib constructs the centered Gaussian law with this covariance
by applying its matrix square root to a standard Gaussian vector. This
includes singular matrices, for which some p-values can agree identically.
-/

namespace OMA.S_g_two_sided_simes

open ProbabilityTheory

/-- Twice the standard normal upper tail beyond the absolute test statistic. -/
noncomputable def twoSidedP (z : ℝ) : ℝ :=
  2 * (gaussianReal 0 1).real (Set.Ioi |z|)

/-- The k-th smallest p-value is at most a threshold exactly when at least
k indices meet that threshold. Counting indices preserves multiplicities. -/
def rejects {m : ℕ} (α : ℝ) (p : Fin m → ℝ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧
    k ≤ (Finset.univ.filter fun i : Fin m => p i ≤ (k : ℝ) * α / (m : ℝ)).card

/-- Under the global null, is the rejection probability at most the nominal
level for every correlation matrix and every number of tests from four on? -/
theorem main :
    ∀ m : ℕ, 4 ≤ m → ∀ R : Matrix (Fin m) (Fin m) ℝ,
      R.PosSemidef → (∀ i, R i i = 1) →
      ∀ α : ℝ, 0 < α → α < 1 →
        multivariateGaussian 0 R
          {x | rejects α (fun i : Fin m => twoSidedP (x i))} ≤ ENNReal.ofReal α := by
  sorry

end OMA.S_g_two_sided_simes
