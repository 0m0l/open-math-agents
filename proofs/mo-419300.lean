import OMAStatements.S_mo_419300
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_419300.main) := by
  intro h
  obtain ⟨C, _, hC⟩ := h 2 le_rfl 1 one_pos 1 (by norm_num)
  have key := hC (fun r => 2 * r ^ (1/2 : ℝ) - 2) (fun r => r ^ (-1/2 : ℝ))
    (fun r => -(1/2) * r ^ (-3/2 : ℝ)) (fun _ => 0) ?_ ?_ ?_ ?_ 0 le_rfl (by simp) (1/2) ⟨by norm_num, by norm_num⟩
  · have hpos : (0:ℝ) < (1/2 : ℝ) ^ (-1/2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    simp only [mul_zero] at key
    have := abs_nonneg ((1/2 : ℝ) ^ (-1/2 : ℝ))
    rw [abs_of_pos hpos] at key
    linarith
  · apply Continuous.continuousOn
    exact (continuous_const.mul (continuous_id.rpow_const (fun x => Or.inr (by norm_num)))).sub
      continuous_const
  · simp
  · intro r hr
    exact ((continuousAt_const.mul (Real.continuousAt_rpow_const r _ (Or.inl hr.1.ne')))).continuousWithinAt
  · intro r hr
    have hr0 : r ≠ 0 := hr.1.ne'
    refine ⟨?_, ?_, ?_⟩
    · have h1 := ((Real.hasDerivAt_rpow_const (p := (1/2 : ℝ)) (Or.inl hr0)).const_mul 2).sub_const 2
      refine h1.congr_deriv ?_
      rw [show (1/2 : ℝ) - 1 = -1/2 by norm_num]
      ring
    · have h1 := Real.hasDerivAt_rpow_const (p := (-1/2 : ℝ)) (Or.inl hr0)
      refine h1.congr_deriv ?_
      rw [show (-1/2 : ℝ) - 1 = -3/2 by norm_num]
      ring
    · have e : r ^ (-3/2 : ℝ) = r ^ (-1/2 : ℝ) / r := by
        rw [show (-3/2 : ℝ) = (-1/2) - 1 by norm_num, Real.rpow_sub_one hr0]
      rw [e]
      push_cast
      field_simp
      ring
