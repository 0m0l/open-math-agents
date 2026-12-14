import OMAStatements.S_mo_350368

open Filter OMA.S_mo_350368

theorem mo350368_norm_lower (x t : ℝ) (hx : 0 < x) :
    2 * Real.pi * |t| / x ≤ ‖parameter x t‖ := by
  simpa [parameter, abs_div, abs_mul, abs_of_pos hx, abs_of_pos Real.pi_pos] using Complex.abs_im_le_norm (parameter x t)

theorem mo350368_sector (α : ℝ) (hα : 0 ≤ α) (hα' : α < Real.pi / 2)
    (x t : ℝ) (hx : 0 < x) (hang : |(parameter x t).arg| ≤ α) :
    |t| ≤ 1 / (2 * Real.pi * Real.cos α) := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hc : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα'⟩
  have hcos : Real.cos α ≤ Real.cos (parameter x t).arg := by
    rw [← Real.cos_abs (parameter x t).arg]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hang
  have hupper : Real.cos α * ‖parameter x t‖ ≤ 1 / x :=
    (mul_le_mul_of_nonneg_right hcos (norm_nonneg _)).trans_eq (by rw [mul_comm, Complex.norm_mul_cos_arg]; rfl)
  have hl := (div_le_iff₀ hx).mp (mo350368_norm_lower x t hx)
  have hu := (le_div_iff₀ hx).mp hupper
  apply (le_div_iff₀ (mul_pos hp hc)).mpr
  calc
    |t| * (2 * Real.pi * Real.cos α) = Real.cos α * (2 * Real.pi * |t|) := by ring
    _ ≤ Real.cos α * (‖parameter x t‖ * x) := mul_le_mul_of_nonneg_left hl hc.le
    _ ≤ 1 := by simpa only [mul_assoc] using hu

theorem OMA.solution : type_of% @OMA.S_mo_350368.main := by
  refine ⟨mo350368_sector, ?_⟩
  intro α hα hα'
  filter_upwards [eventually_gt_atTop (max 0 (1 / (2 * Real.pi * Real.cos α)))] with x hx
  have hx0 : 0 < x := (le_max_left _ _).trans_lt hx
  have ht : 1 / (2 * Real.pi * Real.cos α) < x := (le_max_right _ _).trans_lt hx
  refine ⟨by linarith [abs_of_pos hx0], ?_, ?_⟩
  · by_contra! h
    linarith [mo350368_sector α hα hα' x x hx0 h, abs_of_pos hx0]
  · simpa [abs_of_pos hx0, hx0.ne', mul_div_cancel_right₀] using mo350368_norm_lower x x hx0
