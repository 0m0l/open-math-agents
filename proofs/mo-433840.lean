import OMAStatements.S_mo_433840
import Mathlib

/-!
The first part is a direct computation since star (-1) = -1. For the second, the product
b⁻¹ * (star b)⁻¹ equals (b * conj b)⁻¹ = (normSq b)⁻¹, a positive real, so it is not -1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_433840.main := by
  refine ⟨by norm_num, ?_⟩
  intro b hb h
  rw [← mul_inv, Complex.star_def, Complex.mul_conj] at h
  have h2 : ((Complex.normSq b)⁻¹ : ℝ) = -1 := by exact_mod_cast h
  linarith [inv_pos.2 (Complex.normSq_pos.2 hb)]
