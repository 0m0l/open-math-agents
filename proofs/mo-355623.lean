import OMAStatements.S_mo_355623

-- Credit: @loeforte

open OMA.S_mo_355623

theorem OMA.solution : type_of% @OMA.S_mo_355623.main := by
  intro f p k hp hf
  have hscaleDet : detNum f p k = (f : ℂ) ^ 2 * detDen f p := by
    simp [detNum, detDen, Matrix.det_fin_two] <;> ring
  have hdenForm : detDen f p = (f : ℂ) * (omega f p - star (omega f p)) := by
    simp [detDen, Matrix.det_fin_two] <;> ring
  have hIm : (omega f p).im = Real.sqrt p / 2 := by
    simp [omega, Complex.div_ofNat_im, Complex.div_ofNat_re, Complex.mul_im]
  have hdiff : omega f p - star (omega f p) ≠ 0 := by
    intro hz
    have him := congrArg Complex.im hz
    change (omega f p - (starRingEnd ℂ) (omega f p)).im = 0 at him
    rw [Complex.sub_im, Complex.conj_im, hIm] at him
    grind
  have hden : detDen f p ≠ 0 := by simp_all
  have hscaleNorm : ‖(f : ℂ) ^ 2‖ = f ^ 2 := by simp
  rw [hscaleDet, Complex.norm_mul, hscaleNorm]
  simp_all
