import OMAReductions.R_Green50_green_50_R1

open scoped Pointwise

theorem OMA.solution :
    OMA.R_Green50_green_50_R1.H1 := by
  rintro ⟨C, hC, hcore⟩
  refine ⟨(C : ℝ), Nat.cast_pos.mpr hC, fun n A hAne => ?_⟩
  obtain ⟨W, v, hsub, hbound⟩ := hcore n A hAne
  refine ⟨W, v, hsub, ?_⟩
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hAne.card_pos
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hdens : (A.dens : ℝ) = (A.card : ℝ) / (2 : ℝ) ^ n := by
    simp [Finset.dens, Fintype.card_pi, ZMod.card]
  have hlog_inv : Real.logb 2 (1 / (A.dens : ℝ)) = (n : ℝ) - Real.logb 2 (A.card : ℝ) := by
    rw [hdens, one_div_div, Real.logb_div h2pos.ne' hApos.ne', Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hboundR : (2 : ℝ) ^ n * (A.card : ℝ) ^ C ≤ (2 : ℝ) ^ (Module.finrank (ZMod 2) W + C * n) := by
    exact_mod_cast hbound
  have hlog_le : Real.logb 2 ((2 : ℝ) ^ n * (A.card : ℝ) ^ C) ≤
      Real.logb 2 ((2 : ℝ) ^ (Module.finrank (ZMod 2) W + C * n)) :=
    Real.logb_le_logb_of_le (by norm_num) (mul_pos h2pos (pow_pos hApos C)) hboundR
  rw [Real.logb_mul h2pos.ne' (pow_pos hApos C).ne', Real.logb_pow, Real.logb_pow,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, mul_one] at hlog_le
  push_cast at hlog_le
  rw [hlog_inv]
  linarith
