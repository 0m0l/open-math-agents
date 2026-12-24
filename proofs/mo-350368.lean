import OMAStatements.S_mo_350368

open Filter Real OMA.S_mo_350368

theorem OMA.solution : type_of% @OMA.S_mo_350368.main := by
  have L (x t : ℝ) (h : 0 < x) : 2 * π * |t| ≤ ‖parameter x t‖ * x := by
    simpa [parameter, abs_div, abs_mul, abs_of_pos h, abs_of_pos pi_pos, div_le_iff₀ h] using Complex.abs_im_le_norm (parameter x t)
  refine (fun S => And.intro S ?_) ?_ <;> intro α a b
  · filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (1 / (2 * π * cos α))] with x h t
    have l := L x x h
    rw [abs_of_pos h] at l ⊢
    exact ⟨by linarith, by_contra fun c => by linarith [S α a b x x h (not_lt.1 c), le_abs_self x], le_of_mul_le_mul_right l h⟩
  intro x t y h
  have c : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], b⟩
  have h := mul_le_mul_of_nonneg_left (cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) h) (norm_nonneg (parameter x t))
  rw [cos_abs, Complex.norm_mul_cos_arg] at h
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (L x t y) c.le, (le_div_iff₀ y).1 h]
