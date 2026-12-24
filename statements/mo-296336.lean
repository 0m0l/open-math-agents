import Mathlib

/-!
Source: https://mathoverflow.net/questions/296336
Credit: @Kay0k1

Numerical obstruction only: for a smooth connected double cover of a rational conductor, assuming Riemann-Hurwitz and genus at least two, possible branch counts are exactly the even integers at least six at the numerical level. No surface construction.
-/

namespace OMA.S_mo_296336

theorem main :
  ∀ b : ℕ, (∃ g : ℕ, 2 ≤ g ∧ 2 * (g : ℤ) - 2 = -4 + b) ↔
    6 ≤ b ∧ 2 ∣ b := by
  sorry

end OMA.S_mo_296336
