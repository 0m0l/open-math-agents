import Mathlib

/-!
Source: https://mathoverflow.net/questions/369183
Credit: @Kay0k1

Quadratic distribution step for cyclotomic ratios at opposite roots, including the nonvanishing needed for iteration. No classification of Euler systems.
-/

namespace OMA.S_mo_369183

theorem main :
  ∀ (K : Type) [Field K] (x : K) (a : ℕ), Odd a → x^2 ≠ 1 → x^(2*a) ≠ 1 →
    ((1-x^a)/(1-x)) * ((1-(-x)^a)/(1-(-x))) =
      (1-(x^2)^a)/(1-x^2) ∧ (1-(x^2)^a)/(1-x^2) ≠ 0 := by
  sorry

end OMA.S_mo_369183
