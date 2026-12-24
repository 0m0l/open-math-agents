import Mathlib

/-!
# Blow-up results for semilinear damped wave equations in Einstein-de Sitter spacetime

Alessandro Palmieri, *Blow-up results for semilinear damped wave equations in
Einstein-de Sitter spacetime*, proof of Theorem 1.1 (subcritical case), Section 3:
the iterated logarithmic lower bound for the multiplicative constants D_j.
https://arxiv.org/abs/2009.05372

Credit: @pankajarm

In the iteration argument the constants satisfy D_j at least C D_(j-1)^p p^(-2j)
for every j at least 1, with p greater than 1 and C positive. Taking logarithms and
iterating, the paper obtains (using its summation identities)
log D_j at least p^j log D_0 - (2 log p/(p-1)) ((p^(j+1) - p)/(p-1) - j)
+ (p^j - 1) log C/(p-1) for every j. Below the factor p^(-2j) is written as a
division by p^(2j), and D is any sequence of positive reals with that recursive bound.
-/

namespace OMA.S_arxiv_2009_05372

theorem main : ∀ (p C : ℝ) (D : ℕ → ℝ), 1 < p → 0 < C → (∀ j, 0 < D j) →
    (∀ j : ℕ, C * D j ^ p / p ^ (2 * (j + 1)) ≤ D (j + 1)) →
    ∀ j : ℕ, p ^ j * Real.log (D 0)
        - 2 * Real.log p / (p - 1) * ((p ^ (j + 1) - p) / (p - 1) - j)
        + (p ^ j - 1) * Real.log C / (p - 1) ≤ Real.log (D j) := by
  sorry

end OMA.S_arxiv_2009_05372
