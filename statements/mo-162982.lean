import Mathlib

/-!
# An integral inequality under a Zygmund-type condition

Source: https://mathoverflow.net/questions/162982
Credit: @rynkatze (formalization written with Claude Code, model claude-opus-5-5)

The question (sokho). Let `f : ℝ → ℝ` be continuous and satisfy the Zygmund-type condition
`|f(x + δ) + f(x - δ) - 2 f(x)| ≤ const · |δ| / (log (1/|δ|))^α` for all `|δ| < 1`, where `α > 1/2`.
By the Weiss-Zygmund theorem `f` is absolutely continuous and `f' ∈ L^p` for every `p > 1`. Does the
inequality

  `∫_a^c | (∫_a^x f'(y) (y - a) dy) / (x - a)^2 - (∫_x^c f'(y) (c - y) dy) / (c - x)^2 | dx
      ≤ const · |c - a| / (log (1/|c - a|))^α`

hold for every interval `[a, c]` of length less than `1`? The question has no answer.

Conventions.
* Both conditions are read with the logarithmic factor in the denominator, as in the Weiss-Zygmund
  theorem (modulus `δ / (log (1/δ))^α`); `log (1/δ) > 0` for `0 < δ < 1`, so the real powers are of
  positive numbers.
* `const` in the hypothesis is a constant `K` depending on `f`; `const` in the conclusion is a
  constant `C` that may depend on `f` (and `α`) but not on the interval.
* `f'` is `deriv f`, which agrees almost everywhere with the derivative of the absolutely continuous
  function `f`; the integrals are interval integrals.
-/

namespace OMA.S_mo_162982

/-- Under the Zygmund-type condition with exponent `α > 1/2`, the integral inequality holds on every
interval of length less than `1`, with a constant independent of the interval. -/
theorem main : ∀ α : ℝ, 1 / 2 < α → ∀ f : ℝ → ℝ, Continuous f →
    (∃ K : ℝ, ∀ x δ : ℝ, 0 < |δ| → |δ| < 1 →
      |f (x + δ) + f (x - δ) - 2 * f x| ≤ K * |δ| / Real.log (1 / |δ|) ^ α) →
    ∃ C : ℝ, ∀ a c : ℝ, a < c → c - a < 1 →
      ∫ x in a..c, |(∫ y in a..x, deriv f y * (y - a)) / (x - a) ^ 2 -
          (∫ y in x..c, deriv f y * (c - y)) / (c - x) ^ 2| ≤
        C * (c - a) / Real.log (1 / (c - a)) ^ α := by
  sorry

end OMA.S_mo_162982
