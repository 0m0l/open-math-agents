import OMAStatements.S_mo_239311

open OMA.S_mo_239311

theorem OMA.solution : type_of% @OMA.S_mo_239311.main := by
  intro a b ha hab
  have hb : 0 < b := ha.trans hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z w h
    have hmul : (b : ℂ) * z = (b : ℂ) * w := congrArg Prod.snd h
    exact mul_left_cancel₀ (Complex.ofReal_eq_zero.not.mpr hb.ne') hmul
  · intro z hz
    simp [discMap, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le, hz]
  · intro u v
    simp only [omegaStd, omegaC, discMap, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · nlinarith [mul_pos (sub_pos.mpr hab) (add_pos hb ha)]
