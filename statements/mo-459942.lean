import Mathlib

/-!
# No positive supersolution comparable to 1/(1+x^2) for (1+x^2) phi'' + 3 x phi' + phi = 0
Source: https://mathoverflow.net/questions/459942
The asker considers the equation (1+x^2) phi'' + 3 x phi' + phi = 0 on the real line (the
Sturm-Liouville problem (p phi')' + q phi = 0 with p = (1+x^2)^(3/2), q = (1+x^2)^(1/2)) and asks whether
there is a C^2 supersolution u (that is, L u <= 0) with u comparable to 1/(1+x^2) on all of the
real line. He expects a negative answer. The claim below proves it: no such C^2 function exists.
-/

namespace OMA.S_mo_459942

theorem main : ¬ ∃ u : ℝ → ℝ, ContDiff ℝ 2 u ∧
    (∀ x : ℝ, (1 + x ^ 2) * deriv (deriv u) x + 3 * x * deriv u x + u x ≤ 0) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, u x / C ≤ 1 / (x ^ 2 + 1) ∧ 1 / (x ^ 2 + 1) ≤ C * u x := by
  sorry

end OMA.S_mo_459942
