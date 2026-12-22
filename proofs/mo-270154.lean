import OMAStatements.S_mo_270154
import Mathlib

/-!
Split the commutator and bound each product separately. Real coefficients are fixed by conjugation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_270154.main := by
  intro H _ _ D S a
  constructor
  · rw [show (D + S) * a - a * (D + S) = (D * a - a * D) + (S * a - a * S) by
          rw [add_mul, mul_add]; abel]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (norm_sub_le _ _).trans ?_
    nlinarith [norm_mul_le S a, norm_mul_le a S]
  · intro hD hS t x y
    change inner ℂ (D x + (t : ℂ) • S x) y = inner ℂ x (D y + (t : ℂ) • S y)
    rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hD, hS]
    simp
