import Mathlib

/-!
Source: https://mathoverflow.net/questions/44608
Credit: @Kay0k1

Two-step mixed Frobenius model: an arbitrary upper triangular extension of scalars of squared moduli 1 and q has exactly those two eigenvalue weights, independently of extension data. Not a derivation from standard conjectures.
-/

namespace OMA.S_mo_44608

theorem main :
  ∀ a b c z : ℂ, ∀ q : ℝ, 1 < q → ‖a‖ ^ 2 = 1 → ‖b‖ ^ 2 = q →
    ((∃ x y : ℂ, (x ≠ 0 ∨ y ≠ 0) ∧ a*x+c*y=z*x ∧ b*y=z*y) ↔
      z = a ∨ z = b) ∧ (z = a ∨ z = b → ‖z‖ ^ 2 = 1 ∨ ‖z‖ ^ 2 = q) := by
  sorry

end OMA.S_mo_44608
