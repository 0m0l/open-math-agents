import OMAStatements.S_mo_355623

-- Credit: @loeforte

open OMA.S_mo_355623

theorem OMA.solution : type_of% @OMA.S_mo_355623.main := by
  intro f p k hp hf
  have hscale : detNum f p k = (f : ℂ) ^ 2 * detDen f p := by
    simp [detNum, detDen, Matrix.det_fin_two] <;> ring
  have him : (detDen f p).im = f * Real.sqrt p := by
    simp [detDen, Matrix.det_fin_two, omega, Complex.mul_im, Complex.div_ofNat_im,
      Complex.div_ofNat_re] <;> ring
  have hden : detDen f p ≠ 0 := by
    intro h
    exact mul_ne_zero hf (Real.sqrt_pos.2 hp).ne' (by simpa [h] using him.symm)
  rw [hscale, Complex.norm_mul, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  field_simp [hf, norm_ne_zero_iff.mpr hden]
