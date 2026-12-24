import OMAStatements.S_mo_16655

open OMA.S_mo_16655

theorem OMA.solution : type_of% @OMA.S_mo_16655.main := by
  constructor
  · intro n _ _ A B
    simp only [gramVolume, Matrix.det_mul, Matrix.det_transpose, ← sq,
      Real.sqrt_sq_eq_abs, abs_mul]
  · intro n _ _ s f f' g hs hf' hf
    exact MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
      MeasureTheory.volume hs hf' hf g
