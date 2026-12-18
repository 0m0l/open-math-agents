import OMAStatements.S_mo_303403
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_303403.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K r hK
    simp only
    have hs : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
    have hsq : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK.le
    generalize Real.sqrt K = s at hs hsq ⊢
    subst hsq
    set t := r / (1 / s)
    have h1 := Real.sin_sq_add_cos_sq t
    field_simp
    linear_combination 2 * h1
  · intro K r hK
    simp only
    have hK' : 0 < -K := by linarith
    have hsq : Real.sqrt (-K) ^ 2 = -K := Real.sq_sqrt hK'.le
    have hs : 0 < Real.sqrt (-K) := Real.sqrt_pos.mpr hK'
    generalize Real.sqrt (-K) = s at hs hsq ⊢
    have hK2 : K = -(s ^ 2) := by linarith
    subst hK2
    set t := r / (1 / s)
    have h1 := Real.cosh_sq_sub_sinh_sq t
    field_simp
    linear_combination (-2) * h1
  · intro r; ring
  · intro A K₁ K₂ P₁ P₂ hA hK hP1 _ h1 h2
    have : P₂ ^ 2 < P₁ ^ 2 := by
      rw [h1, h2]; nlinarith [mul_pos (sub_pos.mpr hK) (pow_pos hA 2)]
    exact lt_of_pow_lt_pow_left₀ 2 hP1 this
