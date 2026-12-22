import Mathlib

/-!
# Switching the order of a summation and replacing a series by its analytical continuation

Source: https://mathoverflow.net/questions/438697
Credit: @bry789123-star

The post evaluates the series `∑_{n=1}^∞ 1/(n^2+1)` and states that its correct value
is `(π coth(π) - 1)/2`.  This closed form is what is stated here, with the sum taken
over the positive integers and `coth π` written out as `cosh π / sinh π` (its standard
definition).  The post's wider question (a general theorem about expanding the
summand, switching the order of summation and collecting residues) is not what is
stated.
-/

namespace OMA.S_mo_438697

theorem main : ∑' n : ℕ+, (1 : ℝ) / ((n : ℝ) ^ 2 + 1)
    = (Real.pi * (Real.cosh Real.pi / Real.sinh Real.pi) - 1) / 2 := by
  sorry

end OMA.S_mo_438697
