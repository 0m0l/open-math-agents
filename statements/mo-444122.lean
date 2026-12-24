import Mathlib

/-!
Source: https://mathoverflow.net/questions/444122
Credit: @Kay0k1

Spherical Jacobi model for the quotient, truncated at any higher mode space with nonnegative energy. The constant direction is negative and every two-dimensional pencil contains a nonnegative combination, giving index one. The Gauss map reduction and puncture analysis are not proved.
-/

namespace OMA.S_mo_444122

theorem main :
  ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (E : V → ℝ), E 0 = 0 → (∀ v, 0 ≤ E v) →
    let Q := fun p : ℝ × V => E p.2 - 2 * p.1 ^ 2
    (∀ t : ℝ, t ≠ 0 → Q (t,0) < 0) ∧
    ∀ x y : ℝ × V, ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ 0 ≤ Q (a • x + b • y) := by
  sorry

end OMA.S_mo_444122
