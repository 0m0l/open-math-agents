import Mathlib

/-!
# Existence of linear stochastic differential equation given solution

Source: https://mathoverflow.net/questions/441037
Credit: @jaredwilder

READING CHOICES:
- The source asks whether its real one-dimensional linear SDE variance identity
  v'(t) = 2 A(t) v(t) + sigma(t)^2 forces the radicand v'(t)-2A(t)v(t)
  to be STRICTLY positive.
- We state exactly that proposed necessity as a universal claim and disprove it.
- A, v and sigma are real-valued coefficient functions of real time.
- The variance is assumed strictly positive at all times: this excludes degenerate
  zero-variance counterexamples, and corresponds to nondegenerate Gaussian marginals.
- At a vanishing real diffusion sigma=0, the radicand equals 0 even though
  the variance is positive. Example: a stationary Gaussian X_t = X_0 of
  variance 1 with drift A=0 and diffusion sigma=0.
- The disproof concerns the strict positivity claim. The source's separate
  broad process-existence question is not replaced by a special formula.
-/
namespace OMA.S_mo_441037

theorem main :
    ∀ (A v sigma : ℝ → ℝ),
      (∀ t : ℝ, 0 < v t) →
      (∀ t : ℝ, deriv v t = 2 * A t * v t + (sigma t) ^ 2) →
      ∀ t : ℝ, 0 < deriv v t - 2 * A t * v t := by
  sorry

end OMA.S_mo_441037
