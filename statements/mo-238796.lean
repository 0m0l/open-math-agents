import Mathlib

/-!
# Dirichlet series are not a Taylor-like universal expansion: exp(s) and exp(-s) have none
Source: https://mathoverflow.net/questions/238796
The asker wants to know when a function f(s) can be written as a Dirichlet series
sum a_n / n^s, and whether common functions admit such a decomposition. The claim below
answers the second part for two basic entire functions: for no complex coefficient sequence
and no abscissa sigma does sum_{n >= 1} a_n / n^x (coefficient a n attached to the index
n + 1, series convergent) equal exp(x), respectively exp(-x), for all real x > sigma.
(Hypothesis only on real points, so this is the strongest form.)
-/

namespace OMA.S_mo_238796

theorem main : ∀ (a : ℕ → ℂ) (σ : ℝ),
    ¬ (∀ x : ℝ, σ < x →
        HasSum (fun n : ℕ => a n / (((n + 1 : ℕ) : ℂ)) ^ (x : ℂ)) (Complex.exp (x : ℂ))) ∧
    ¬ (∀ x : ℝ, σ < x →
        HasSum (fun n : ℕ => a n / (((n + 1 : ℕ) : ℂ)) ^ (x : ℂ)) (Complex.exp (-(x : ℂ)))) := by
  sorry

end OMA.S_mo_238796
