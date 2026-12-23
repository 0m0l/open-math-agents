import OMAStatements.S_mo_360529

open MeasureTheory Set
open scoped FourierTransform

namespace OMA.P_mo_360529

private theorem integrable_indicator_Ioc_const (a b : ℝ) (c : ℂ) :
    Integrable ((Ioc a b).indicator (fun _ => c)) := by
  rw [integrable_indicator_iff measurableSet_Ioc]
  exact integrableOn_const (by simp [Real.volume_Ioc])

/-- Evaluating the Fourier integral at the two endpoints gives inverse-frequency decay,
as in the unit-interval estimate in mo-163438. -/
private theorem norm_mul_fourier_indicator_le (a b : ℝ) (c : ℂ) (y : ℝ) :
    ‖y‖ * ‖𝓕 ((Ioc a b).indicator (fun _ => c)) y‖ ≤ 2 * ‖c‖ / (2 * Real.pi) := by
  by_cases hab : b ≤ a
  · rw [Ioc_eq_empty (not_lt_of_ge hab), indicator_empty, Real.fourier_real_eq]
    simp only [smul_zero, integral_zero, norm_zero, mul_zero]
    positivity
  have hab' : a ≤ b := (lt_of_not_ge hab).le
  by_cases hy : y = 0
  · rw [hy, norm_zero, zero_mul]
    positivity
  let k : ℂ := -2 * (Real.pi : ℂ) * (y : ℂ) * Complex.I
  have hk : k ≠ 0 := by simp [k, Real.pi_ne_zero, hy, Complex.I_ne_zero]
  have hphase (t : ℝ) : (↑(-2 * Real.pi * t * y) : ℂ) * Complex.I = k * (t : ℂ) := by
    push_cast
    dsimp [k]
    ring
  have hunit (t : ℝ) : ‖Complex.exp (k * (t : ℂ))‖ = 1 := by
    rw [← hphase]
    exact Complex.norm_exp_ofReal_mul_I _
  have hformula :
      𝓕 ((Ioc a b).indicator (fun _ => c)) y =
        ((Complex.exp (k * (b : ℂ)) - Complex.exp (k * (a : ℂ))) / k) * c := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp_rw [hphase, ← indicator_smul_apply (Ioc a b)
      (fun t : ℝ => Complex.exp (k * (t : ℂ))) (fun _ => c), smul_eq_mul]
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hab',
      intervalIntegral.integral_mul_const, integral_exp_mul_complex hk]
  have hmul :
      k * 𝓕 ((Ioc a b).indicator (fun _ => c)) y =
        (Complex.exp (k * (b : ℂ)) - Complex.exp (k * (a : ℂ))) * c := by
    rw [hformula, ← mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ hk]
  have hnorm : ‖k‖ = 2 * Real.pi * ‖y‖ := by
    simp [k, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [le_div_iff₀ (by positivity : 0 < 2 * Real.pi), mul_comm _ (2 * Real.pi),
    ← mul_assoc, ← hnorm, ← norm_mul, hmul, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa only [hunit, one_add_one_eq_two] using
    (norm_sub_le (Complex.exp (k * (b : ℂ))) (Complex.exp (k * (a : ℂ))))

private theorem memLp_fourier_indicator (a b : ℝ) (c : ℂ) {p : ℝ} (hp : 1 < p) :
    MemLp (𝓕 ((Ioc a b).indicator (fun _ => c))) (ENNReal.ofReal p) := by
  let g : ℝ → ℂ := (Ioc a b).indicator (fun _ => c)
  change MemLp (𝓕 g) (ENNReal.ofReal p)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hcont : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (integrable_indicator_Ioc_const a b c)
  let M : ℝ := ∫ x, ‖g x‖
  let C : ℝ := 2 * ‖c‖ / (2 * Real.pi)
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbound (y : ℝ) : (1 + ‖y‖) * ‖𝓕 g y‖ ≤ M + C := by
    rw [add_mul, one_mul]
    exact add_le_add
      (VectorFourier.norm_fourierIntegral_le_integral_norm 𝐞 volume (innerₗ ℝ) g y)
      (norm_mul_fourier_indicator_le a b c y)
  refine (integrable_norm_rpow_iff hcont.aestronglyMeasurable
    (ne_of_gt (ENNReal.ofReal_pos.mpr hp0)) ENNReal.ofReal_ne_top).mp ?_
  rw [ENNReal.toReal_ofReal hp0.le]
  have hdecay : Integrable (fun y : ℝ => (1 + ‖y‖) ^ (-p)) :=
    integrable_one_add_norm (by simpa using hp)
  refine (hdecay.const_mul ((M + C) ^ p)).mono'
    (hcont.norm.rpow_const (fun _ => Or.inr hp0.le)).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    Real.rpow_neg_eq_inv_rpow, ← Real.mul_rpow (add_nonneg hM hC)
      (inv_nonneg.mpr (by positivity : 0 ≤ 1 + ‖y‖)), ← div_eq_mul_inv]
  exact Real.rpow_le_rpow (norm_nonneg _)
    ((le_div_iff₀ (by positivity)).2 (by simpa only [mul_comm] using hbound y)) hp0.le

end OMA.P_mo_360529

theorem OMA.solution : type_of% @OMA.S_mo_360529.main := by
  intro ι s a b c f hf p hp
  let g (i : ι) : ℝ → ℂ := (Ioc (a i) (b i)).indicator (fun _ => c i)
  have hsum (y : ℝ) : 𝓕 f y = ∑ i ∈ s, 𝓕 (g i) y := by
    simp only [Real.fourier_eq, hf, Finset.smul_sum]
    exact integral_finsetSum s fun i _ => (Real.fourierIntegral_convergent_iff y).2
      (OMA.P_mo_360529.integrable_indicator_Ioc_const (a i) (b i) (c i))
  rw [funext hsum]
  exact memLp_finsetSum s fun i _ =>
    OMA.P_mo_360529.memLp_fourier_indicator (a i) (b i) (c i) hp
