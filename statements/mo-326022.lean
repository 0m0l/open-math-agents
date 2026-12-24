import Mathlib

/-!
Source: https://mathoverflow.net/questions/326022
Credit: @Kay0k1

Explicit inverse character coefficients through degree four for the binomial
coproduct on a single centered Gaussian symbol (variance C, fourth moment 3C^2).
Convolution cancellation determines g uniquely and gives the Wick quartic.
This is the polynomial Gaussian sector, not a general decorated tree recursion.
-/

namespace OMA.S_mo_326022

theorem main :
  ∀ C : ℝ, ∃! g : ℝ × ℝ × ℝ × ℝ,
    (g.1 = 0 ∧ g.2.1 + C = 0 ∧ g.2.2.1 + 3*g.1*C = 0 ∧
      g.2.2.2 + 6*g.2.1*C + 3*C^2 = 0) ∧
    ∀ x : ℝ, x^4 + 4*g.1*x^3 + 6*g.2.1*x^2 + 4*g.2.2.1*x + g.2.2.2 =
      x^4 - 6*C*x^2 + 3*C^2 := by
  sorry

end OMA.S_mo_326022
