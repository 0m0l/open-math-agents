import Mathlib

/-!
Source: https://mathoverflow.net/questions/458199
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the Knapp-example numerology that fixes the conjectured exponent range, not an assessment of the arXiv proof. For the extension operator of the sphere in R^n tested on a cap of radius delta, the L^p norm of the data is delta^((n-1)/p) and the output has size delta^(n-1) on a tube of volume delta^(-(n+1)). Proved: the resulting family of inequalities delta^(n-1) * (delta^(-(n+1)))^(1/q) <= C * (delta^(n-1))^(1/p) holds uniformly for all 0 < delta < 1 with some constant C if and only if q >= ((n+1)/(n-1)) * p/(p-1), which is the scaling line of the restriction conjecture. This is a necessary condition only; sufficiency is the conjecture and is not addressed.
-/

namespace OMA.S_mo_458199

theorem main :
  ∀ n p q : ℝ, 1 < n → 1 < p → 0 < q →
    ((∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 →
        δ ^ (n - 1) * (δ ^ (-(n + 1))) ^ (1 / q) ≤ C * (δ ^ (n - 1)) ^ (1 / p))
      ↔ (n + 1) / (n - 1) * (p / (p - 1)) ≤ q) := by
  sorry

end OMA.S_mo_458199
