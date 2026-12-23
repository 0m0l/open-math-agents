import Mathlib

/-!
# A singular-kernel boundary limit (one-dimensional case)
Source: https://mathoverflow.net/questions/337264

The asker wants `L = lim_{s -> 1} (1-s) * int_Omega (u(x)-u(y)) / |x-y|^(d+2s) dy` for a point `x`
on the boundary of a bounded `C^1` domain `Omega`. We settle the case `d = 1`, `Omega = (0,1)`,
`x = 0`, `u` of class `C^2`. The kernel is `|x-y|^(1+2s)`.

Claim.
* If `u'(0) <> 0`, the integral does not converge: for every `s` with `1/2 <= s < 1` the
  integrand is not integrable on `(0,1)`, so the limit has no meaning.
* If `u'(0) = 0`, the limit exists and equals `-u''(0)/4`.
-/

namespace OMA.S_mo_337264

open Filter Topology MeasureTheory

theorem main : ∀ u : ℝ → ℝ, ContDiff ℝ 2 u →
    (deriv u 0 ≠ 0 → ∀ s : ℝ, 1 / 2 ≤ s → s < 1 →
      ¬ IntegrableOn (fun y : ℝ => (u 0 - u y) / |0 - y| ^ (1 + 2 * s)) (Set.Ioo 0 1)) ∧
    (deriv u 0 = 0 →
      Tendsto (fun s : ℝ => (1 - s) * ∫ y in Set.Ioo (0 : ℝ) 1, (u 0 - u y) / |0 - y| ^ (1 + 2 * s))
        (𝓝[<] 1) (𝓝 (-(deriv (deriv u) 0) / 4))) := by
  sorry

end OMA.S_mo_337264
