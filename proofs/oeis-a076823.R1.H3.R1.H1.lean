import OMAReductions.R_oeis_a076823_R1_H3_R1

open MeasureTheory Filter Real

private theorem weight (s p : ℝ) :
    -(2*π) * max s 0 + 2*π*p + 1 ≤ exp (2*π*p) * (2 * (1 + exp (2*π*s))⁻¹) := by
  let a := 2*π * max s 0
  have ha : 0 ≤ a := by unfold a; positivity
  have h : 1 + exp (2*π*s) ≤ 2 * exp a := by
    have := exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left s 0)
      (by positivity : 0 ≤ 2*π))
    unfold a at *
    linarith [one_le_exp_iff.mpr ha]
  rw [neg_mul,neg_add_eq_sub]
  apply (Real.add_one_le_exp _).trans
  rw [exp_sub,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [← div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  simpa [a] using h

theorem OMA.solution : OMA.R_oeis_a076823_R1_H3_R1.H1 := by
  intro μ hm hi
  let p := ∫ s, max s 0 ∂μ
  let w (s : ℝ) := (1 + exp (2*π*s))⁻¹
  have iw : Integrable w μ := by
    apply (integrable_const (1:ℝ)).mono' (by unfold w; fun_prop)
    apply ae_of_all
    intro s
    unfold w
    rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [exp_pos (2*π*s)])
  have h := integral_mono (((hi.const_mul (-(2*π))).add (integrable_const (2*π*p))).add
      (integrable_const (1:ℝ))) ((iw.const_mul 2).const_mul (exp (2*π*p)))
      (fun s => weight s p)
  rw [integral_add' ((hi.const_mul _).add (integrable_const _)) (integrable_const _),
    integral_add' (hi.const_mul _) (integrable_const _),
    integral_const_mul,integral_const_mul,integral_const_mul] at h
  simp only [integral_const_mul,integral_const,probReal_univ,one_smul] at h
  change -(2*π)*p + 2*π*p + 1 ≤ exp (2*π*p) * (2 * ∫ s, w s ∂μ) at h
  rw [neg_mul,exp_neg,inv_eq_one_div,div_le_iff₀ (by positivity),mul_comm _ (exp _)]
  change 1 ≤ exp (2*π*p) * (2 * ∫ s, w s ∂μ)
  linarith
