import OMAStatements.S_mo_160324
import Mathlib

/-!
Write f*f - g*g = f*(f-g) + (f-g)*g and bound both terms with the triangle inequality and
submultiplicativity of the norm.
-/

theorem OMA.solution : type_of% @OMA.S_mo_160324.main := by
  intro A _ f g M hf hg
  have h : f * f - g * g = f * (f - g) + (f - g) * g := by noncomm_ring
  rw [h]
  have h1 := norm_mul_le f (f - g)
  have h2 := norm_mul_le (f - g) g
  have h3 := norm_add_le (f * (f - g)) ((f - g) * g)
  have hn := norm_nonneg (f - g)
  nlinarith [mul_le_mul_of_nonneg_right hf hn, mul_le_mul_of_nonneg_left hg hn]
