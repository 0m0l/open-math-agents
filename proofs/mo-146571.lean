import OMAStatements.S_mo_146571

open OMA.S_mo_146571

namespace OMA.P_mo_146571

lemma key (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (∫ t in (0 : ℝ)..1, y * Real.exp (Real.log (x / y) * t)) =
      if x = y then x else (x - y) / (Real.log x - Real.log y) := by
  rw [intervalIntegral.integral_const_mul]
  split_ifs with h
  · subst h
    simp [div_self (ne_of_gt hx)]
  · have hne : x / y ≠ 1 := by
      intro h1
      apply h
      field_simp at h1
      linarith
    have hc : Real.log (x / y) ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one (div_pos hx hy) hne
    have hc2 : Real.log x - Real.log y ≠ 0 := by
      rwa [← Real.log_div hx.ne' hy.ne']
    rw [intervalIntegral.integral_comp_mul_left (fun t => Real.exp t) hc, integral_exp]
    simp only [mul_zero, mul_one, Real.exp_zero, smul_eq_mul]
    rw [Real.exp_log (div_pos hx hy), Real.log_div hx.ne' hy.ne']
    field_simp

end OMA.P_mo_146571

theorem OMA.solution : type_of% @OMA.S_mo_146571.main := by
  intro Ω _ f g hf hg hfpos hgpos
  have heq : ∀ ω, logMean f g ω =
      if f ω = g ω then f ω else (f ω - g ω) / (Real.log (f ω) - Real.log (g ω)) :=
    fun ω => OMA.P_mo_146571.key (f ω) (g ω) (hfpos ω) (hgpos ω)
  refine ⟨?_, heq⟩
  have hfun : logMean f g = fun ω =>
      if f ω = g ω then f ω else (f ω - g ω) / (Real.log (f ω) - Real.log (g ω)) :=
    funext heq
  rw [hfun]
  refine Measurable.ite (measurableSet_eq_fun hf hg) hf ?_
  exact (hf.sub hg).div (hf.log.sub hg.log)
