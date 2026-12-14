import Mathlib

/-!
# The exponent `γ*(n)` of the insulated conductivity problem

Source: https://arxiv.org/abs/2103.14143, introduction, the remark right after equation (qe)
(Ben Weinkove, "The insulated conductivity problem, effective gradient estimates and the
maximum principle").

For `n ≥ 4` the paper lets `γ* = γ*(n)` be the positive solution of the quadratic equation
`(n-2) γ² + (n² - 4n + 5) γ - (n² - 5n + 5) = 0` and states, with "One can check that",
that `0 < γ* < 1`, that `γ*(n)` increases to `1` as `n → ∞`, and that the equation has no
positive solution for `n = 2` or `n = 3`. These claims are stated here, with `n` a natural
number and `γ` a real number:

* for `n ≥ 4` the equation has exactly one positive solution, and every positive solution is
  below `1`;
* for `n ≥ 4` the positive solution for `n` is smaller than the positive solution for `n + 1`;
* any choice `s n` of positive solutions for `n ≥ 4` tends to `1`;
* for `n = 2` and `n = 3` there is no positive solution.

Credit: @yhay81

Not stated here: the main theorem of the paper (the gradient estimate for `0 < γ < γ*(n)`)
and the question whether `γ*(n)` is the optimal exponent.
-/

namespace OMA.S_arxiv_2103_14143

/-- The quadratic of equation (qe): `(n-2) γ² + (n² - 4n + 5) γ - (n² - 5n + 5)`. -/
def f (n : ℕ) (γ : ℝ) : ℝ :=
  ((n : ℝ) - 2) * γ ^ 2 + ((n : ℝ) ^ 2 - 4 * n + 5) * γ - ((n : ℝ) ^ 2 - 5 * n + 5)

theorem main :
    (∀ n : ℕ, 4 ≤ n → (∃! γ : ℝ, 0 < γ ∧ f n γ = 0) ∧ ∀ γ : ℝ, 0 < γ → f n γ = 0 → γ < 1) ∧
    (∀ n : ℕ, 4 ≤ n → ∀ γ γ' : ℝ, 0 < γ → f n γ = 0 → 0 < γ' → f (n + 1) γ' = 0 → γ < γ') ∧
    (∀ s : ℕ → ℝ, (∀ n : ℕ, 4 ≤ n → 0 < s n ∧ f n (s n) = 0) →
      Filter.Tendsto s Filter.atTop (nhds 1)) ∧
    (∀ γ : ℝ, 0 < γ → f 2 γ ≠ 0 ∧ f 3 γ ≠ 0) := by
  sorry

end OMA.S_arxiv_2103_14143
