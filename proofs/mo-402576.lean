import OMAStatements.S_mo_402576

-- Problem: Generalization(s) of variation diminishing property to multivariate case
-- Upstream: formal-conjectures statements/mo-402576.lean:0 (declaration OMA.S_mo_402576.main)
-- Credit: @queelius (Alexander Richard Towell)

namespace OMA_mo_402576

open OMA.S_mo_402576 MeasureTheory ProbabilityTheory Filter Topology Real
open scoped BigOperators NNReal

/-! ### Part 1: Density and moments of gaussian = gaussianReal 0 (1/2) -/

private local instance : IsProbabilityMeasure gaussian := by
  unfold gaussian
  infer_instance

private lemma half_ne_zero_nnreal : ((1 / 2 : ℝ≥0)) ≠ 0 := by norm_num

private lemma gaussianPDFReal_half (x : ℝ) :
    gaussianPDFReal 0 (1 / 2 : ℝ≥0) x = (Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2) := by
  simp only [gaussianPDFReal_def]
  have h1 : (2 : ℝ) * Real.pi * ((1 / 2 : ℝ≥0) : ℝ) = Real.pi := by push_cast; ring
  have h2 : -(x - 0) ^ 2 / (2 * ((1 / 2 : ℝ≥0) : ℝ)) = -x ^ 2 := by push_cast; ring
  rw [h1, h2]

private lemma integrable_gaussian_iff {f : ℝ → ℝ} :
    Integrable f gaussian ↔ Integrable (fun x : ℝ => f x * Real.exp (-x ^ 2)) volume := by
  unfold gaussian
  rw [gaussianReal_of_var_ne_zero _ half_ne_zero_nnreal,
    integrable_withDensity_iff (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  have heq : (fun x : ℝ => f x * (gaussianPDF 0 (1 / 2 : ℝ≥0) x).toReal) =
      fun x : ℝ => (Real.sqrt Real.pi)⁻¹ * (f x * Real.exp (-x ^ 2)) := by
    ext x
    rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),
      gaussianPDFReal_half]
    ring
  rw [heq]
  have hne : (Real.sqrt Real.pi)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr Real.pi_pos).ne'
  exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hne) _

private lemma integral_gaussian_eq (f : ℝ → ℝ) :
    ∫ x, f x ∂gaussian = (Real.sqrt Real.pi)⁻¹ * ∫ x, Real.exp (-x ^ 2) * f x := by
  unfold gaussian
  rw [integral_gaussianReal_eq_integral_smul half_ne_zero_nnreal]
  simp_rw [gaussianPDFReal_half, smul_eq_mul, mul_assoc]
  rw [integral_const_mul]

private lemma integrable_pow_mul_exp_neg_sq (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k * Real.exp (-x ^ 2)) volume := by
  have hdom : Integrable (fun x : ℝ => ((k.factorial : ℝ) * 2 ^ k) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  refine hdom.mono' ((continuous_pow k).mul (Real.continuous_exp.comp (continuous_pow 2).neg)).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  have hbound : |x| ^ k ≤ (k.factorial : ℝ) * 2 ^ k * Real.exp ((1 / 2 : ℝ) * x ^ 2) := by
    have hsq : (|x| ^ 2 / 2) ^ k / (k.factorial : ℝ) ≤ Real.exp (|x| ^ 2 / 2) :=
      Real.pow_div_factorial_le_exp (|x| ^ 2 / 2) (by positivity) k
    by_cases hx1 : |x| ≤ 1
    · have hp1 : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg x) hx1
      have hf1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
      have h21 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      have he1 : (1 : ℝ) ≤ Real.exp ((1 / 2 : ℝ) * x ^ 2) := Real.one_le_exp (by positivity)
      have hge1 : (1 : ℝ) ≤ (k.factorial : ℝ) * 2 ^ k * Real.exp ((1 / 2 : ℝ) * x ^ 2) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hf1 h21) he1
      linarith
    · push Not at hx1
      have hp2 : |x| ^ k ≤ (|x| ^ 2) ^ k :=
        pow_le_pow_left₀ (abs_nonneg x) (by nlinarith) k
      have hsq' : (|x| ^ 2) ^ k ≤ (k.factorial : ℝ) * 2 ^ k * Real.exp ((1 / 2 : ℝ) * x ^ 2) := by
        have hpos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
        have hmul := (div_le_iff₀ hpos).mp hsq
        rw [div_pow] at hmul
        have hmul2 := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)).mp hmul
        rw [sq_abs] at hmul2 ⊢
        have : x ^ 2 / 2 = (1 / 2 : ℝ) * x ^ 2 := by ring
        rw [this] at hmul2
        linarith
      exact hp2.trans hsq'
  calc
    |x| ^ k * Real.exp (-x ^ 2)
        ≤ ((k.factorial : ℝ) * 2 ^ k * Real.exp ((1 / 2 : ℝ) * x ^ 2)) * Real.exp (-x ^ 2) :=
          mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
    _ = ((k.factorial : ℝ) * 2 ^ k) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2; ring

private lemma integrable_pow_gaussian (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) gaussian :=
  integrable_gaussian_iff.mpr (integrable_pow_mul_exp_neg_sq k)

private lemma tendsto_pow_mul_exp_neg_sq_atTop (k : ℕ) :
    Tendsto (fun x : ℝ => x ^ k * Real.exp (-x ^ 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => ((k + 1).factorial : ℝ) / x ^ (k + 2)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun x : ℝ => x ^ (k + 2)) atTop atTop :=
      tendsto_pow_atTop (by omega)
    exact tendsto_const_nhds.div_atTop hpow
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (by linarith : 0 < x),
    abs_of_pos (Real.exp_pos _)]
  have hexp : (x ^ 2) ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ Real.exp (x ^ 2) :=
    Real.pow_div_factorial_le_exp (x ^ 2) (sq_nonneg x) (k + 1)
  have hexp_pos : 0 < Real.exp (x ^ 2) := Real.exp_pos _
  have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
  have hinv : Real.exp (-x ^ 2) ≤ ((k + 1).factorial : ℝ) / (x ^ 2) ^ (k + 1) := by
    rw [Real.exp_neg, le_div_iff₀ (by positivity)]
    have hmul := (div_le_iff₀ hfac_pos).mp hexp
    have := (inv_mul_le_iff₀ hexp_pos).mpr hmul
    linarith
  calc
    x ^ k * Real.exp (-x ^ 2)
        ≤ x ^ k * (((k + 1).factorial : ℝ) / (x ^ 2) ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = ((k + 1).factorial : ℝ) / x ^ (k + 2) := by
          rw [← pow_mul]
          have hx0 : x ≠ 0 := by linarith
          field_simp [hx0]
          rw [← pow_add]
          have hexp2 : k + (k + 2) = 2 * (k + 1) := by ring
          rw [hexp2]

private lemma tendsto_pow_mul_exp_neg_sq_atBot (k : ℕ) :
    Tendsto (fun x : ℝ => x ^ k * Real.exp (-x ^ 2)) atBot (𝓝 0) := by
  have hcomp := (tendsto_pow_mul_exp_neg_sq_atTop k).comp tendsto_neg_atBot_atTop
  have heq : (fun x : ℝ => x ^ k * Real.exp (-x ^ 2)) =
      fun x => (-1 : ℝ) ^ k * (((-x) ^ k) * Real.exp (-(-x) ^ 2)) := by
    ext x
    rw [neg_sq, neg_pow]
    have h1 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    linear_combination (x ^ k * Real.exp (-x ^ 2)) * (1 - h1)
  rw [heq]
  simpa [Function.comp] using hcomp.const_mul ((-1 : ℝ) ^ k)

private lemma gaussian_moment_odd (k : ℕ) :
    ∫ x, x ^ (2 * k + 1) ∂gaussian = 0 := by
  rw [integral_gaussian_eq]
  have h0 : ∫ x, Real.exp (-x ^ 2) * x ^ (2 * k + 1) = 0 := by
    have hneg : ∫ x : ℝ, Real.exp (-(-x) ^ 2) * (-x) ^ (2 * k + 1) =
        ∫ x : ℝ, Real.exp (-x ^ 2) * x ^ (2 * k + 1) :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
        (MeasurableEquiv.neg ℝ).measurableEmbedding (fun x : ℝ => Real.exp (-x ^ 2) * x ^ (2 * k + 1))
    have hodd : (fun x : ℝ => Real.exp (-(-x) ^ 2) * (-x) ^ (2 * k + 1)) =
        fun x => -(Real.exp (-x ^ 2) * x ^ (2 * k + 1)) := by
      ext x
      rw [neg_sq, Odd.neg_pow ⟨k, rfl⟩]
      ring
    rw [hodd, integral_neg] at hneg
    linarith
  rw [h0, mul_zero]

private lemma gaussian_moment_0 : ∫ _x : ℝ, (1 : ℝ) ∂gaussian = 1 := by
  simp [gaussian]

private lemma gaussian_moment_1 : ∫ x : ℝ, x ∂gaussian = 0 := by
  simpa using gaussian_moment_odd 0

private lemma gaussian_moment_3 : ∫ x : ℝ, x ^ 3 ∂gaussian = 0 := by
  simpa using gaussian_moment_odd 1

private lemma gaussian_moment_2 : ∫ x : ℝ, x ^ 2 ∂gaussian = 1 / 2 := by
  have hdiff : ∫ x : ℝ, (x ^ 2 - 1 / 2) * Real.exp (-x ^ 2) = 0 := by
    have hderiv : ∀ x : ℝ,
        HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) * (t * Real.exp (-t ^ 2)))
          ((x ^ 2 - 1 / 2) * Real.exp (-x ^ 2)) x := by
      intro x
      have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2)) (Real.exp (-x ^ 2) * (-2 * x)) x :=
        (((hasDerivAt_pow 2 x).fun_neg).congr_deriv (by norm_num)).exp
      exact (((hasDerivAt_id x).mul h1).const_mul (-(1 / 2 : ℝ))).congr_deriv (by simp only [id_eq]; ring)
    have hint : Integrable (fun x : ℝ => (x ^ 2 - 1 / 2) * Real.exp (-x ^ 2)) volume := by
      have heq : (fun x : ℝ => (x ^ 2 - 1 / 2) * Real.exp (-x ^ 2)) =
          fun x => x ^ 2 * Real.exp (-x ^ 2) - (1 / 2) * (x ^ 0 * Real.exp (-x ^ 2)) := by
        ext x; ring
      rw [heq]
      exact (integrable_pow_mul_exp_neg_sq 2).sub ((integrable_pow_mul_exp_neg_sq 0).const_mul _)
    have htop : Tendsto (fun t : ℝ => -(1 / 2 : ℝ) * (t * Real.exp (-t ^ 2))) atTop (𝓝 0) := by
      simpa using (tendsto_pow_mul_exp_neg_sq_atTop 1).const_mul (-(1 / 2 : ℝ))
    have hbot : Tendsto (fun t : ℝ => -(1 / 2 : ℝ) * (t * Real.exp (-t ^ 2))) atBot (𝓝 0) := by
      simpa using (tendsto_pow_mul_exp_neg_sq_atBot 1).const_mul (-(1 / 2 : ℝ))
    simpa using integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop
  rw [integral_gaussian_eq]
  have h1 : ∫ x : ℝ, Real.exp (-x ^ 2) * x ^ 2 = (1 / 2) * ∫ x : ℝ, Real.exp (-x ^ 2) := by
    have hsub : ∫ x : ℝ, (x ^ 2 * Real.exp (-x ^ 2) - (1 / 2) * Real.exp (-x ^ 2)) = 0 := by
      simpa [sub_mul] using hdiff
    rw [integral_sub (integrable_pow_mul_exp_neg_sq 2)
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).congr (by filter_upwards with x; simp) |>.const_mul _)] at hsub
    rw [integral_const_mul] at hsub
    have hcomm : ∫ x : ℝ, Real.exp (-x ^ 2) * x ^ 2 = ∫ x : ℝ, x ^ 2 * Real.exp (-x ^ 2) := by
      congr 1; ext x; ring
    linarith
  rw [h1]
  have hg0 : (Real.sqrt Real.pi)⁻¹ * ∫ x : ℝ, Real.exp (-x ^ 2) = 1 := by
    have h0 := gaussian_moment_0
    rw [integral_gaussian_eq] at h0
    simpa using h0
  linarith

private lemma gaussian_moment_4 : ∫ x : ℝ, x ^ 4 ∂gaussian = 3 / 4 := by
  have hdiff : ∫ x : ℝ, (x ^ 4 - (3 / 2) * x ^ 2) * Real.exp (-x ^ 2) = 0 := by
    have hderiv : ∀ x : ℝ,
        HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) * (t ^ 3 * Real.exp (-t ^ 2)))
          ((x ^ 4 - (3 / 2) * x ^ 2) * Real.exp (-x ^ 2)) x := by
      intro x
      have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2)) (Real.exp (-x ^ 2) * (-2 * x)) x :=
        (((hasDerivAt_pow 2 x).fun_neg).congr_deriv (by norm_num)).exp
      exact (((hasDerivAt_pow 3 x).mul h1).const_mul (-(1 / 2 : ℝ))).congr_deriv (by norm_num; ring)
    have hint : Integrable (fun x : ℝ => (x ^ 4 - (3 / 2) * x ^ 2) * Real.exp (-x ^ 2)) volume := by
      have heq : (fun x : ℝ => (x ^ 4 - (3 / 2) * x ^ 2) * Real.exp (-x ^ 2)) =
          fun x => x ^ 4 * Real.exp (-x ^ 2) - (3 / 2) * (x ^ 2 * Real.exp (-x ^ 2)) := by
        ext x; ring
      rw [heq]
      exact (integrable_pow_mul_exp_neg_sq 4).sub ((integrable_pow_mul_exp_neg_sq 2).const_mul _)
    have htop : Tendsto (fun t : ℝ => -(1 / 2 : ℝ) * (t ^ 3 * Real.exp (-t ^ 2))) atTop (𝓝 0) := by
      simpa using (tendsto_pow_mul_exp_neg_sq_atTop 3).const_mul (-(1 / 2 : ℝ))
    have hbot : Tendsto (fun t : ℝ => -(1 / 2 : ℝ) * (t ^ 3 * Real.exp (-t ^ 2))) atBot (𝓝 0) := by
      simpa using (tendsto_pow_mul_exp_neg_sq_atBot 3).const_mul (-(1 / 2 : ℝ))
    simpa using integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop
  rw [integral_gaussian_eq]
  have h1 : ∫ x : ℝ, Real.exp (-x ^ 2) * x ^ 4 = (3 / 2) * ∫ x : ℝ, Real.exp (-x ^ 2) * x ^ 2 := by
    have hsub : ∫ x : ℝ, (x ^ 4 * Real.exp (-x ^ 2) - (3 / 2) * (x ^ 2 * Real.exp (-x ^ 2))) = 0 := by
      simpa [sub_mul, mul_assoc] using hdiff
    rw [integral_sub (integrable_pow_mul_exp_neg_sq 4) ((integrable_pow_mul_exp_neg_sq 2).const_mul _),
      integral_const_mul] at hsub
    have hc4 : ∫ x : ℝ, Real.exp (-x ^ 2) * x ^ 4 = ∫ x : ℝ, x ^ 4 * Real.exp (-x ^ 2) := by
      congr 1; ext x; ring
    have hc2 : ∫ x : ℝ, Real.exp (-x ^ 2) * x ^ 2 = ∫ x : ℝ, x ^ 2 * Real.exp (-x ^ 2) := by
      congr 1; ext x; ring
    linarith
  rw [h1]
  have hg2 : (Real.sqrt Real.pi)⁻¹ * ∫ x : ℝ, Real.exp (-x ^ 2) * x ^ 2 = 1 / 2 := by
    have h2 := gaussian_moment_2
    rw [integral_gaussian_eq] at h2
    exact h2
  linarith

private lemma integrable_fst_pow (k : ℕ) :
    Integrable (fun t : ℝ × ℝ => t.1 ^ k) (gaussian.prod gaussian) :=
  (integrable_pow_gaussian k).comp_fst gaussian

private lemma integrable_snd_pow (k : ℕ) :
    Integrable (fun t : ℝ × ℝ => t.2 ^ k) (gaussian.prod gaussian) :=
  (integrable_pow_gaussian k).comp_snd gaussian

private lemma integral_prod_fst_pow (k : ℕ) :
    ∫ t : ℝ × ℝ, t.1 ^ k ∂(gaussian.prod gaussian) = ∫ x : ℝ, x ^ k ∂gaussian := by
  rw [integral_prod _ (integrable_fst_pow k)]
  simp [gaussian]

private lemma integral_prod_snd_pow (k : ℕ) :
    ∫ t : ℝ × ℝ, t.2 ^ k ∂(gaussian.prod gaussian) = ∫ y : ℝ, y ^ k ∂gaussian := by
  rw [integral_prod _ (integrable_snd_pow k)]
  simp [gaussian]

/-! ### Part 2: Explicit heat formulas, connectedness, path, and monotonicity -/

private lemma heat_polynomial_eq (z : ℝ × ℝ) :
    heat polynomial z = z.1 ^ 2 - z.2 ^ 4 - 3 * z.2 ^ 2 - 3 / 20 := by
  unfold heat polynomial
  have hexp : (fun t : ℝ × ℝ => (z + t).1 ^ 2 + 1 / 10 - (z + t).2 ^ 4) =
      fun t : ℝ × ℝ =>
        ((z.1 ^ 2 + 1 / 10 - z.2 ^ 4) + 2 * z.1 * t.1 + t.1 ^ 2) +
        ((-4 * z.2 ^ 3) * t.2 + (-6 * z.2 ^ 2) * t.2 ^ 2 + (-4 * z.2) * t.2 ^ 3 + (-1) * t.2 ^ 4) := by
    ext t; simp only [Prod.fst_add, Prod.snd_add]; ring
  rw [hexp]
  have h0 : Integrable (fun _ : ℝ × ℝ => z.1 ^ 2 + 1 / 10 - z.2 ^ 4) (gaussian.prod gaussian) :=
    integrable_const _
  have h1 : Integrable (fun t : ℝ × ℝ => 2 * z.1 * t.1) (gaussian.prod gaussian) := by
    simpa only [pow_one] using (integrable_fst_pow 1).const_mul (2 * z.1)
  have h2 : Integrable (fun t : ℝ × ℝ => t.1 ^ 2) (gaussian.prod gaussian) := integrable_fst_pow 2
  have h3 : Integrable (fun t : ℝ × ℝ => (-4 * z.2 ^ 3) * t.2) (gaussian.prod gaussian) := by
    simpa only [pow_one] using (integrable_snd_pow 1).const_mul (-4 * z.2 ^ 3)
  have h4 : Integrable (fun t : ℝ × ℝ => (-6 * z.2 ^ 2) * t.2 ^ 2) (gaussian.prod gaussian) :=
    (integrable_snd_pow 2).const_mul (-6 * z.2 ^ 2)
  have h5 : Integrable (fun t : ℝ × ℝ => (-4 * z.2) * t.2 ^ 3) (gaussian.prod gaussian) :=
    (integrable_snd_pow 3).const_mul (-4 * z.2)
  have h6 : Integrable (fun t : ℝ × ℝ => (-1 : ℝ) * t.2 ^ 4) (gaussian.prod gaussian) :=
    (integrable_snd_pow 4).const_mul (-1)
  rw [integral_add ((h0.fun_add h1).fun_add h2) (((h3.fun_add h4).fun_add h5).fun_add h6),
    integral_add (h0.fun_add h1) h2, integral_add h0 h1,
    integral_add ((h3.fun_add h4).fun_add h5) h6, integral_add (h3.fun_add h4) h5, integral_add h3 h4]
  simp only [integral_const, integral_const_mul, smul_eq_mul]
  have hm1 : ∫ t : ℝ × ℝ, t.1 ∂(gaussian.prod gaussian) = 0 := by
    have h := integral_prod_fst_pow 1
    simp only [pow_one] at h
    exact h.trans gaussian_moment_1
  have hm2 : ∫ t : ℝ × ℝ, t.1 ^ 2 ∂(gaussian.prod gaussian) = 1 / 2 :=
    (integral_prod_fst_pow 2).trans gaussian_moment_2
  have hn1 : ∫ t : ℝ × ℝ, t.2 ∂(gaussian.prod gaussian) = 0 := by
    have h := integral_prod_snd_pow 1
    simp only [pow_one] at h
    exact h.trans gaussian_moment_1
  have hn2 : ∫ t : ℝ × ℝ, t.2 ^ 2 ∂(gaussian.prod gaussian) = 1 / 2 :=
    (integral_prod_snd_pow 2).trans gaussian_moment_2
  have hn3 : ∫ t : ℝ × ℝ, t.2 ^ 3 ∂(gaussian.prod gaussian) = 0 :=
    (integral_prod_snd_pow 3).trans gaussian_moment_3
  have hn4 : ∫ t : ℝ × ℝ, t.2 ^ 4 ∂(gaussian.prod gaussian) = 3 / 4 :=
    (integral_prod_snd_pow 4).trans gaussian_moment_4
  have hprob : (gaussian.prod gaussian).real Set.univ = 1 := by
    simp [Measure.real, gaussian]
  rw [hprob, hm1, hm2, hn1, hn2, hn3, hn4]
  ring

private lemma isConnected_pos_polynomial : IsConnected {z : ℝ × ℝ | 0 < polynomial z} := by
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ {z : ℝ × ℝ | 0 < polynomial z} := by
    simp [polynomial]
  have hpc : IsPathConnected {z : ℝ × ℝ | 0 < polynomial z} := by
    refine ⟨(0, 0), h0, fun z hz => ?_⟩
    have h1 : JoinedIn {w : ℝ × ℝ | 0 < polynomial w} (0, 0) (z.1, 0) := by
      refine ⟨{
        toFun := fun t => ((t : ℝ) * z.1, 0)
        continuous_toFun := (continuous_subtype_val.mul continuous_const).prodMk continuous_const
        source' := by simp
        target' := by simp }, fun t => ?_⟩
      change 0 < ((t : ℝ) * z.1) ^ 2 + 1 / 10 - (0 : ℝ) ^ 4
      nlinarith [sq_nonneg ((t : ℝ) * z.1)]
    have h2 : JoinedIn {w : ℝ × ℝ | 0 < polynomial w} (z.1, 0) z := by
      refine ⟨{
        toFun := fun t => (z.1, (t : ℝ) * z.2)
        continuous_toFun := continuous_const.prodMk (continuous_subtype_val.mul continuous_const)
        source' := by simp
        target' := by simp }, fun t => ?_⟩
      change 0 < z.1 ^ 2 + 1 / 10 - ((t : ℝ) * z.2) ^ 4
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have hpow : ((t : ℝ) * z.2) ^ 4 ≤ z.2 ^ 4 := by
        rw [mul_pow]
        have ht4 : (t : ℝ) ^ 4 ≤ 1 := pow_le_one₀ ht0 ht1
        have hz4 : 0 ≤ z.2 ^ 4 := by positivity
        nlinarith
      change 0 < z.1 ^ 2 + 1 / 10 - z.2 ^ 4 at hz
      linarith
    exact h1.trans h2
  exact hpc.isConnected

private lemma not_isConnected_pos_heat_polynomial :
    ¬ IsConnected {z : ℝ × ℝ | 0 < heat polynomial z} := by
  intro hconn
  let S := {z : ℝ × ℝ | 0 < heat polynomial z}
  let U := {z : ℝ × ℝ | z.1 < 0}
  let V := {z : ℝ × ℝ | 0 < z.1}
  have hU : IsOpen U := isOpen_lt continuous_fst continuous_const
  have hV : IsOpen V := isOpen_lt continuous_const continuous_fst
  have hsub : S ⊆ U ∪ V := by
    intro z hz
    simp only [S, Set.mem_setOf_eq, heat_polynomial_eq] at hz
    by_cases h0 : z.1 = 0
    · rw [h0] at hz
      have h4 : 0 ≤ z.2 ^ 4 := by positivity
      have h2 : 0 ≤ z.2 ^ 2 := sq_nonneg _
      linarith
    · rcases lt_or_gt_of_ne h0 with hlt | hgt
      · exact Or.inl hlt
      · exact Or.inr hgt
  have hSU : (S ∩ U).Nonempty := ⟨(-1, 0), by simp [S, U, heat_polynomial_eq]; norm_num, by simp [U]⟩
  have hSV : (S ∩ V).Nonempty := ⟨(1, 0), by simp [S, V, heat_polynomial_eq]; norm_num, by simp [V]⟩
  obtain ⟨z, _, hzU, hzV⟩ := hconn.2 U V hU hV hsub hSU hSV
  simp only [U, V, Set.mem_setOf_eq] at hzU hzV
  linarith

private lemma heat_affine_eq (a b c : ℝ) (z : ℝ × ℝ) :
    heat (affine a b c) z = affine a b c z := by
  unfold heat affine
  have hexp : (fun t : ℝ × ℝ => a * (z + t).1 + b * (z + t).2 + c) =
      fun t : ℝ × ℝ => (a * z.1 + b * z.2 + c) + a * t.1 + b * t.2 := by
    ext t; simp only [Prod.fst_add, Prod.snd_add]; ring
  rw [hexp]
  have h0 : Integrable (fun _ : ℝ × ℝ => a * z.1 + b * z.2 + c) (gaussian.prod gaussian) :=
    integrable_const _
  have h1 : Integrable (fun t : ℝ × ℝ => a * t.1) (gaussian.prod gaussian) := by
    simpa only [pow_one] using (integrable_fst_pow 1).const_mul a
  have h2 : Integrable (fun t : ℝ × ℝ => b * t.2) (gaussian.prod gaussian) := by
    simpa only [pow_one] using (integrable_snd_pow 1).const_mul b
  rw [integral_add (h0.fun_add h1) h2, integral_add h0 h1]
  simp only [integral_const, integral_const_mul, smul_eq_mul]
  have hm1 : ∫ t : ℝ × ℝ, t.1 ∂(gaussian.prod gaussian) = 0 := by
    have h := integral_prod_fst_pow 1
    simp only [pow_one] at h
    exact h.trans gaussian_moment_1
  have hn1 : ∫ t : ℝ × ℝ, t.2 ∂(gaussian.prod gaussian) = 0 := by
    have h := integral_prod_snd_pow 1
    simp only [pow_one] at h
    exact h.trans gaussian_moment_1
  have hprob : (gaussian.prod gaussian).real Set.univ = 1 := by
    simp [Measure.real, gaussian]
  rw [hprob, hm1, hn1]
  ring

private lemma path_alternates :
    ∃ u : ℕ → ℝ, StrictMono u ∧
      ∀ n, heat Prod.fst (path (u n)) * heat Prod.fst (path (u (n + 1))) < 0 := by
  refine ⟨fun n => Real.pi / 2 + (n : ℝ) * Real.pi, ?_, ?_⟩
  · intro m n hmn
    have hlt : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
    nlinarith [Real.pi_pos]
  · intro n
    have hfst : (Prod.fst : ℝ × ℝ → ℝ) = affine 1 0 0 := by ext z; simp [affine]
    rw [hfst, heat_affine_eq, heat_affine_eq]
    simp only [affine, path, one_mul, zero_mul, add_zero]
    have hs1 : Real.sin (Real.pi / 2 + (n : ℝ) * Real.pi) = (-1 : ℝ) ^ n := by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Real.sin_add_pi, ih, pow_succ]
        ring
    have hs2 : Real.sin (Real.pi / 2 + ((n + 1 : ℕ) : ℝ) * Real.pi) = (-1 : ℝ) ^ (n + 1) := by
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Real.sin_add_pi, hs1, pow_succ]
      ring
    rw [hs1, hs2, pow_succ]
    have hsq : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    nlinarith

/-! ### Part 3: Rotational invariance of 2D Gaussian and transverse identity -/

private noncomputable def rotEquiv (θ : ℝ) : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun t := (t.1 * Real.cos θ - t.2 * Real.sin θ, t.1 * Real.sin θ + t.2 * Real.cos θ)
  invFun t := (t.1 * Real.cos θ + t.2 * Real.sin θ, -t.1 * Real.sin θ + t.2 * Real.cos θ)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' c x := by ext <;> simp <;> ring
  left_inv t := by
    have hsc := Real.sin_sq_add_cos_sq θ
    ext <;> dsimp
    · linear_combination t.1 * hsc
    · linear_combination t.2 * hsc
  right_inv t := by
    have hsc := Real.sin_sq_add_cos_sq θ
    ext <;> dsimp
    · linear_combination t.1 * hsc
    · linear_combination t.2 * hsc

private lemma det_rotEquiv (θ : ℝ) : LinearMap.det (rotEquiv θ).toLinearMap = 1 := by
  let e : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun p => ![p.1, p.2]
      invFun := fun v => (v 0, v 1)
      map_add' := fun x y => by ext i; fin_cases i <;> rfl
      map_smul' := fun c x => by ext i; fin_cases i <;> rfl
      left_inv := fun _ => rfl
      right_inv := fun v => by ext i; fin_cases i <;> rfl }
  have he_apply : ∀ p : ℝ × ℝ, e p = ![p.1, p.2] := fun _ => rfl
  have hrot_apply : ∀ t : ℝ × ℝ, rotEquiv θ t =
      (t.1 * Real.cos θ - t.2 * Real.sin θ, t.1 * Real.sin θ + t.2 * Real.cos θ) := fun _ => rfl
  let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) := Module.Basis.ofEquivFun e
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hb0 : b 0 = (1, 0) := by
    apply b.repr.injective; ext i
    rw [b.repr_self, Module.Basis.ofEquivFun_repr_apply, he_apply]
    cases i using Fin.cases with
    | zero => rw [Finsupp.single_eq_same]; rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rw [Finsupp.single_eq_of_ne (by decide : Fin.succ (0 : Fin 1) ≠ (0 : Fin 2))]; rfl
      | succ k => exact Fin.elim0 k
  have hb1 : b 1 = (0, 1) := by
    apply b.repr.injective; ext i
    rw [b.repr_self, Module.Basis.ofEquivFun_repr_apply, he_apply]
    cases i using Fin.cases with
    | zero => rw [Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]; rfl
    | succ j =>
      cases j using Fin.cases with
      | zero =>
        have h1 : Fin.succ (0 : Fin 1) = (1 : Fin 2) := rfl
        rw [h1, Finsupp.single_eq_same]; rfl
      | succ k => exact Fin.elim0 k
  have hmat : ∀ i j : Fin 2, LinearMap.toMatrix b b (rotEquiv θ).toLinearMap i j =
      e ((rotEquiv θ) (b j)) i := fun i j => by
    rw [LinearMap.toMatrix_apply, Module.Basis.ofEquivFun_repr_apply]; rfl
  rw [hmat, hmat, hmat, hmat, hb0, hb1, hrot_apply, hrot_apply, he_apply, he_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  linear_combination Real.sin_sq_add_cos_sq θ

private lemma measurePreserving_rotEquiv_volume (θ : ℝ) :
    MeasurePreserving (rotEquiv θ) (volume : Measure (ℝ × ℝ)) volume := by
  have hdet : |(rotEquiv θ).toLinearMap.det| = 1 := by rw [det_rotEquiv, abs_one]
  have hmeas : Measurable (rotEquiv θ) := (rotEquiv θ).toContinuousLinearEquiv.continuous.measurable
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs]
  have hpre := Measure.addHaar_preimage_linearMap volume (f := (rotEquiv θ).toLinearMap)
    (by rw [det_rotEquiv]; norm_num) s
  simpa [hdet] using hpre

private lemma measurePreserving_rotEquiv_gaussian (θ : ℝ) :
    MeasurePreserving (rotEquiv θ) (gaussian.prod gaussian) (gaussian.prod gaussian) := by
  have hmeas : Measurable (rotEquiv θ) := (rotEquiv θ).toContinuousLinearEquiv.continuous.measurable
  refine ⟨hmeas, ?_⟩
  let dens : ℝ × ℝ → ENNReal := fun t =>
    ENNReal.ofReal ((Real.sqrt Real.pi)⁻¹ ^ 2 * Real.exp (-(t.1 ^ 2 + t.2 ^ 2)))
  have hdens_meas : Measurable dens := by unfold dens; fun_prop
  have hprod : gaussian.prod gaussian = (volume : Measure (ℝ × ℝ)).withDensity dens := by
    refine Measure.prod_eq (μ := gaussian) (ν := gaussian) fun s t hs ht => ?_
    rw [withDensity_apply _ (hs.prod ht)]
    have hvol : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) := rfl
    rw [hvol]
    have hfactor : ∀ p : ℝ × ℝ, dens p = gaussianPDF 0 (1 / 2 : ℝ≥0) p.1 * gaussianPDF 0 (1 / 2 : ℝ≥0) p.2 := by
      intro p
      simp only [dens, gaussianPDF_def, gaussianPDFReal_half]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show -(p.1 ^ 2 + p.2 ^ 2) = -p.1 ^ 2 + -p.2 ^ 2 by ring, Real.exp_add]
      ring
    simp_rw [hfactor]
    rw [← lintegral_indicator (hs.prod ht)]
    have hind : (s ×ˢ t).indicator (fun p : ℝ × ℝ => gaussianPDF 0 (1 / 2 : ℝ≥0) p.1 * gaussianPDF 0 (1 / 2 : ℝ≥0) p.2) =
        fun p => s.indicator (gaussianPDF 0 (1 / 2 : ℝ≥0)) p.1 * t.indicator (gaussianPDF 0 (1 / 2 : ℝ≥0)) p.2 := by
      ext ⟨x, y⟩
      by_cases hx : x ∈ s <;> by_cases hy : y ∈ t <;> simp [Set.indicator, hx, hy]
    have hmeas_ind : Measurable (fun p : ℝ × ℝ =>
        s.indicator (gaussianPDF 0 (1 / 2 : ℝ≥0)) p.1 * t.indicator (gaussianPDF 0 (1 / 2 : ℝ≥0)) p.2) :=
      (((measurable_gaussianPDF _ _).indicator hs).comp measurable_fst).mul
        (((measurable_gaussianPDF _ _).indicator ht).comp measurable_snd)
    rw [hind, lintegral_prod _ hmeas_ind.aemeasurable]
    simp_rw [lintegral_const_mul _ ((measurable_gaussianPDF _ _).indicator ht),
      lintegral_mul_const _ ((measurable_gaussianPDF _ _).indicator hs),
      lintegral_indicator hs, lintegral_indicator ht]
    unfold gaussian
    rw [gaussianReal_of_var_ne_zero _ half_ne_zero_nnreal,
      withDensity_apply _ hs, withDensity_apply _ ht]
  rw [hprod]
  ext s hs
  rw [Measure.map_apply hmeas hs, withDensity_apply _ (hmeas hs), withDensity_apply _ hs]
  have hmp := measurePreserving_rotEquiv_volume θ
  have hinv : ∀ t : ℝ × ℝ, dens (rotEquiv θ t) = dens t := by
    intro t
    have hrad : (rotEquiv θ t).1 ^ 2 + (rotEquiv θ t).2 ^ 2 = t.1 ^ 2 + t.2 ^ 2 := by
      simp only [rotEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      linear_combination (t.1 ^ 2 + t.2 ^ 2) * Real.sin_sq_add_cos_sq θ
    simp only [dens, hrad]
  have hlint := hmp.setLIntegral_comp_preimage_emb
    (rotEquiv θ).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    dens s
  rw [← hlint]
  refine setLIntegral_congr_fun (hmeas hs) fun t _ => (hinv t).symm

private lemma heat_line_eq_transverse (f : ℝ × ℝ → ℝ) (b : ℝ × ℝ) (θ : ℝ)
    (hint : ∀ u : ℝ, Integrable (fun t : ℝ × ℝ => f (point b θ (u + t.1) t.2)) (gaussian.prod gaussian))
    (u : ℝ) :
    heat f (point b θ u 0) = ∫ x : ℝ, transverse f b θ (u + x) ∂gaussian := by
  unfold heat transverse
  have hmp := measurePreserving_rotEquiv_gaussian θ
  have hcomp := hmp.integral_comp
    (rotEquiv θ).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun t : ℝ × ℝ => f (point b θ u 0 + t))
  rw [← hcomp]
  have heq : (fun t : ℝ × ℝ => f (point b θ u 0 + rotEquiv θ t)) =
      fun t : ℝ × ℝ => f (point b θ (u + t.1) t.2) := by
    ext t
    congr 1
    simp only [point, rotEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    ext <;> dsimp <;> ring
  rw [heq]
  exact integral_prod _ (hint u)

/-! ### Part 4: Strict total positivity of the exponential kernel det(exp(v_i t_j)) > 0 -/

private lemma exp_poly_roots_le :
    ∀ (m : ℕ) (v : Fin (m + 1) → ℝ) (a : Fin (m + 1) → ℝ),
      StrictMono v → (∃ i, a i ≠ 0) →
      ∀ (t : Fin (m + 1) → ℝ), StrictMono t →
        ¬ (∀ j : Fin (m + 1), ∑ i : Fin (m + 1), a i * Real.exp (v i * t j) = 0)
  | 0, v, a, _, ha, t, _, hzero => by
      obtain ⟨i, hi⟩ := ha
      fin_cases i
      have h0 := hzero 0
      simp at h0
      exact hi h0
  | m + 1, v, a, hv, ha, t, ht, hzero => by
      let ψ : ℝ → ℝ := fun x =>
        a 0 + ∑ i : Fin (m + 1), a i.succ * Real.exp ((v i.succ - v 0) * x)
      have hψ_zero : ∀ j : Fin (m + 2), ψ (t j) = 0 := by
        intro j
        have hsum := hzero j
        rw [Fin.sum_univ_succ] at hsum
        have hmul : Real.exp (-v 0 * t j) * (a 0 * Real.exp (v 0 * t j) +
            ∑ i : Fin (m + 1), a i.succ * Real.exp (v i.succ * t j)) = 0 := by
          rw [hsum, mul_zero]
        rw [mul_add, Finset.mul_sum] at hmul
        have h0_eq : Real.exp (-v 0 * t j) * (a 0 * Real.exp (v 0 * t j)) = a 0 := by
          rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
          simp
        have htail : ∑ i : Fin (m + 1), Real.exp (-v 0 * t j) * (a i.succ * Real.exp (v i.succ * t j)) =
            ∑ i : Fin (m + 1), a i.succ * Real.exp ((v i.succ - v 0) * t j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
          congr 2; ring
        rw [h0_eq, htail] at hmul
        exact hmul
      by_cases htail0 : ∀ i : Fin (m + 1), a i.succ = 0
      · obtain ⟨i, hi⟩ := ha
        cases i using Fin.cases with
        | zero =>
          have h0 := hψ_zero 0
          simp [ψ, htail0] at h0
          exact hi h0
        | succ j => exact hi (htail0 j)
      · push Not at htail0
        obtain ⟨i₀, hi₀⟩ := htail0
        have hderiv : ∀ x : ℝ, HasDerivAt ψ
            (∑ i : Fin (m + 1), (a i.succ * (v i.succ - v 0)) * Real.exp ((v i.succ - v 0) * x)) x := by
          intro x
          have hsum : HasDerivAt (fun y : ℝ => ∑ i : Fin (m + 1), a i.succ * Real.exp ((v i.succ - v 0) * y))
              (∑ i : Fin (m + 1), (a i.succ * (v i.succ - v 0)) * Real.exp ((v i.succ - v 0) * x)) x :=
            (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (m + 1)))) fun i _ =>
              (((hasDerivAt_id x).const_mul (v i.succ - v 0)).exp).const_mul (a i.succ)).congr_deriv
              (Finset.sum_congr rfl fun i _ => by simp only [id_eq]; ring)
          simpa [ψ] using hsum.const_add (a 0)
        -- Rolle's theorem between t j.castSucc and t j.succ for each j : Fin (m + 1)
        have hrolle : ∀ j : Fin (m + 1), ∃ s ∈ Set.Ioo (t j.castSucc) (t j.succ),
            ∑ i : Fin (m + 1), (a i.succ * (v i.succ - v 0)) * Real.exp ((v i.succ - v 0) * s) = 0 := by
          intro j
          have hlt : t j.castSucc < t j.succ := ht (Fin.castSucc_lt_succ)
          have hcont : ContinuousOn ψ (Set.Icc (t j.castSucc) (t j.succ)) :=
            (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
          obtain ⟨s, hs, hds⟩ := exists_deriv_eq_zero hlt hcont
            ((hψ_zero j.castSucc).trans (hψ_zero j.succ).symm)
          rw [(hderiv s).deriv] at hds
          exact ⟨s, hs, hds⟩
        choose s hs_mem hs_zero using hrolle
        have hs_mono : StrictMono s := by
          intro j₁ j₂ hj
          have h1 : s j₁ < t j₁.succ := (hs_mem j₁).2
          have h2 : t j₁.succ ≤ t j₂.castSucc := ht.monotone (by exact Fin.succ_le_castSucc_iff.mpr hj)
          have h3 : t j₂.castSucc < s j₂ := (hs_mem j₂).1
          linarith
        have hv' : StrictMono (fun i : Fin (m + 1) => v i.succ - v 0) :=
          fun i₁ i₂ hi => sub_lt_sub_right (hv (Fin.succ_lt_succ_iff.mpr hi)) (v 0)
        have ha' : ∃ i : Fin (m + 1), a i.succ * (v i.succ - v 0) ≠ 0 := by
          refine ⟨i₀, mul_ne_zero hi₀ (sub_ne_zero.mpr (hv (Fin.succ_pos i₀)).ne')⟩
        exact exp_poly_roots_le m _ _ hv' ha' s hs_mono hs_zero

private lemma exp_vandermonde_ne_zero {m : ℕ} (v t : Fin m → ℝ)
    (hv : StrictMono v) (ht : StrictMono t) :
    (Matrix.of fun i j : Fin m => Real.exp (v i * t j)).det ≠ 0 := by
  cases m with
  | zero => simp
  | succ k =>
    intro hdet
    let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of fun i j => Real.exp (v i * t j)
    obtain ⟨a, ha_ne, ha_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (show M.transpose.det = 0 by
      rw [Matrix.det_transpose]; exact hdet)
    have ha_ex : ∃ i, a i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact ha_ne (funext hall)
    refine exp_poly_roots_le k v a hv ha_ex t ht fun j => ?_
    have hj := congrFun ha_mul j
    simpa [M, Matrix.mulVec, dotProduct, mul_comm] using hj

private lemma exp_vandermonde_pos :
    ∀ (m : ℕ) (v t : Fin m → ℝ), StrictMono v → StrictMono t →
      0 < (Matrix.of fun i j : Fin m => Real.exp (v i * t j)).det
  | 0, _, _, _, _ => by simp
  | m + 1, v, t, hv, ht => by
      -- Fix t_0 < ... < t_{m-1} and let last coordinate x vary in (t_{m-1}, infty)
      let t_of : ℝ → Fin (m + 1) → ℝ := fun x j =>
        if h : j = Fin.last m then x else t j
      let D : ℝ → ℝ := fun x => (Matrix.of fun i j : Fin (m + 1) => Real.exp (v i * t_of x j)).det
      have hD_t : D (t (Fin.last m)) =
          (Matrix.of fun i j : Fin (m + 1) => Real.exp (v i * t j)).det := by
        dsimp only [D]
        congr 1; ext i j
        simp only [Matrix.of_apply, t_of]
        split_ifs with h
        · rw [h]
        · rfl
      have hD_cont : Continuous D := by
        dsimp only [D]
        simp_rw [Matrix.det_apply]
        refine continuous_finset_sum _ fun σ _ => ?_
        refine Continuous.const_smul (continuous_finset_prod Finset.univ fun j _ => ?_) _
        simp only [Matrix.of_apply, t_of]
        split_ifs
        · exact Real.continuous_exp.comp (continuous_const.mul continuous_id)
        · exact continuous_const
      -- Minor of top-left m x m block is positive by IH
      let v_init : Fin m → ℝ := fun i => v i.castSucc
      let t_init : Fin m → ℝ := fun j => t j.castSucc
      have hminor_pos : 0 < (Matrix.of fun i j : Fin m => Real.exp (v_init i * t_init j)).det :=
        exp_vandermonde_pos m v_init t_init
          (fun a b hab => hv (Fin.castSucc_lt_castSucc_iff.mpr hab))
          (fun a b hab => ht (Fin.castSucc_lt_castSucc_iff.mpr hab))
      -- Laplace expansion along last column gives D(x) = sum_i c_i * exp(v_i * x) with c_{last} = minor > 0
      let c : Fin (m + 1) → ℝ := fun i =>
        (-1 : ℝ) ^ ((i : ℕ) + m) *
          ((Matrix.of fun r s : Fin (m + 1) => Real.exp (v r * t s)).submatrix i.succAbove (Fin.last m).succAbove).det
      have hD_exp : ∀ x : ℝ, D x = ∑ i : Fin (m + 1), c i * Real.exp (v i * x) := by
        intro x
        dsimp only [D]
        rw [Matrix.det_succ_column _ (Fin.last m)]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [c, Matrix.of_apply, t_of, ↓reduceDIte, Fin.val_last]
        have hsub : (Matrix.of fun r s : Fin (m + 1) => Real.exp (v r * t_of x s)).submatrix
            i.succAbove (Fin.last m).succAbove =
            (Matrix.of fun r s : Fin (m + 1) => Real.exp (v r * t s)).submatrix
            i.succAbove (Fin.last m).succAbove := by
          ext r s
          simp only [Matrix.submatrix_apply, Matrix.of_apply, t_of]
          have hne : (Fin.last m).succAbove s ≠ Fin.last m := Fin.succAbove_ne (Fin.last m) s
          simp [hne]
        rw [hsub]
        ring
      have hclast : c (Fin.last m) = (Matrix.of fun i j : Fin m => Real.exp (v_init i * t_init j)).det := by
        simp only [c, Fin.val_last]
        have hpow : (-1 : ℝ) ^ (m + m) = 1 := by
          rw [← two_mul, pow_mul]; norm_num
        rw [hpow, one_mul]
        congr 1
        ext r s
        simp [v_init, t_init, Fin.succAbove_last]
      -- D(x) / exp(v_last * x) -> c(last) > 0 as x -> +infty
      have htend : Tendsto (fun x : ℝ => D x * Real.exp (-(v (Fin.last m)) * x)) atTop (𝓝 (c (Fin.last m))) := by
        have hrewrite : (fun x : ℝ => D x * Real.exp (-(v (Fin.last m)) * x)) =
            fun x => c (Fin.last m) + ∑ i : Fin m, c i.castSucc * Real.exp ((v i.castSucc - v (Fin.last m)) * x) := by
          ext x
          rw [hD_exp x, Fin.sum_univ_castSucc, add_mul, Finset.sum_mul]
          have hlast_t : c (Fin.last m) * Real.exp (v (Fin.last m) * x) * Real.exp (-(v (Fin.last m)) * x) =
              c (Fin.last m) := by
            rw [mul_assoc, ← Real.exp_add]; simp
          rw [hlast_t, add_comm]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_assoc, ← Real.exp_add]
          congr 2; ring
        rw [hrewrite]
        have hsum0 : Tendsto (fun x : ℝ => ∑ i : Fin m, c i.castSucc * Real.exp ((v i.castSucc - v (Fin.last m)) * x))
            atTop (𝓝 0) := by
          have := tendsto_finset_sum (Finset.univ : Finset (Fin m)) fun i _ => by
            have hneg : v i.castSucc - v (Fin.last m) < 0 := sub_neg.mpr (hv (Fin.castSucc_lt_last i))
            have hbot : Tendsto (fun x : ℝ => (v i.castSucc - v (Fin.last m)) * x) atTop atBot :=
              Tendsto.const_mul_atTop_of_neg hneg tendsto_id
            simpa using (Real.tendsto_exp_atBot.comp hbot).const_mul (c i.castSucc)
          simpa using this
        simpa using hsum0.const_add (c (Fin.last m))
      have hpos_ev : ∀ᶠ x in atTop, 0 < D x := by
        filter_upwards [htend.eventually (Ioi_mem_nhds (hclast ▸ hminor_pos))] with x hx
        have hmul : 0 < D x * Real.exp (-(v (Fin.last m)) * x) := hx
        exact pos_of_mul_pos_left hmul (Real.exp_pos _).le
      obtain ⟨M, hM⟩ := eventually_atTop.mp hpos_ev
      let X : ℝ := max (t (Fin.last m) + 1) M
      have hX_gt : t (Fin.last m) < X := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hDX_pos : 0 < D X := hM X (le_max_right _ _)
      -- For every x >= t (Fin.last m), t_of x is StrictMono, so D x != 0
      have hD_ne : ∀ x ∈ Set.Icc (t (Fin.last m)) X, D x ≠ 0 := by
        intro x hx
        have htx : StrictMono (t_of x) := by
          intro j₁ j₂ hj
          simp only [t_of]
          by_cases h2 : j₂ = Fin.last m
          · have h1 : j₁ ≠ Fin.last m := ne_of_lt (lt_of_lt_of_le hj (Fin.le_last j₂))
            simp only [h1, h2, ↓reduceDIte]
            exact lt_of_lt_of_le (ht (h2 ▸ hj)) hx.1
          · have h1 : j₁ ≠ Fin.last m := ne_of_lt (lt_of_lt_of_le hj (Fin.le_last j₂))
            simp only [h1, h2, ↓reduceDIte]
            exact ht hj
        exact exp_vandermonde_ne_zero v (t_of x) hv htx
      rw [← hD_t]
      by_contra hle
      push Not at hle
      have hlt : D (t (Fin.last m)) < 0 := lt_of_le_of_ne hle (hD_ne _ ⟨le_refl _, hX_gt.le⟩)
      have h0_mem : (0 : ℝ) ∈ Set.Icc (D (t (Fin.last m))) (D X) := ⟨hlt.le, hDX_pos.le⟩
      obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc hX_gt.le hD_cont.continuousOn h0_mem
      exact hD_ne x₀ hx₀_mem hx₀_eq

/-! ### Part 5: 1D sign-change partition and Gaussian variation diminution -/

private def hasAltUpTo (g : ℝ → ℝ) (j : ℕ) (x : ℝ) : Prop :=
  ∃ u : Fin (j + 1) → ℝ, StrictMono u ∧ (∀ i, u i ≤ x) ∧
    ∀ i : Fin j, g (u i.castSucc) * g (u i.succ) < 0

private lemma sign_partition (g : ℝ → ℝ) (hg : Continuous g) (n : ℕ) (hnot : ¬ alternates g n) :
    ∃ (k : ℕ) (_hk : k < n) (ε : ℝ) (_hε : ε = 1 ∨ ε = -1) (b : Fin k → ℝ),
      StrictMono b ∧
      ∀ t : ℝ, (∀ j : Fin k, t ≠ b j) →
        0 ≤ ε * (-1 : ℝ) ^ (Finset.univ.filter fun j : Fin k => b j < t).card * g t := by
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    exact hnot ⟨fun _ => 0, fun i j h => absurd h (by omega), fun i => Fin.elim0 i⟩
  -- Pick maximum k < n such that alternates g k
  have hex_k : ∃ k : ℕ, k < n ∧ alternates g k ∧ ∀ m, k < m → ¬ alternates g m := by
    let P : ℕ → Prop := fun m => alternates g m
    classical
    have h0 : P 0 := ⟨fun _ => 0, fun i j h => absurd h (by omega), fun i => Fin.elim0 i⟩
    have hbd : ∀ m, P m → m < n := by
      intro m hm
      by_contra hge
      push Not at hge
      rcases hm with ⟨u, hu, hsign⟩
      refine hnot ⟨fun i => u ⟨i.1, by omega⟩, fun i j hij => hu (by simpa using hij), fun i => ?_⟩
      dsimp only
      have h1 : (⟨i.castSucc.1, by omega⟩ : Fin (m + 1)) = (⟨i.1, by omega⟩ : Fin m).castSucc := by ext; rfl
      have h2 : (⟨i.succ.1, by omega⟩ : Fin (m + 1)) = (⟨i.1, by omega⟩ : Fin m).succ := by ext; rfl
      rw [h1, h2]
      exact hsign ⟨i.1, by omega⟩
    let S : Finset ℕ := (Finset.range n).filter P
    have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn_pos, h0⟩⟩
    let k := S.max' hSne
    have hk_mem := S.max'_mem hSne
    have hk_lt : k < n := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
    have hk_alt : alternates g k := (Finset.mem_filter.mp hk_mem).2
    refine ⟨k, hk_lt, hk_alt, fun m hkm hm => ?_⟩
    have hm_lt : m < n := hbd m hm
    have hm_mem : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt, hm⟩
    exact absurd (S.le_max' m hm_mem) (not_le_of_gt hkm)
  obtain ⟨k, hk_lt, hk_alt, hk_max⟩ := hex_k
  have hnot_succ : ¬ alternates g (k + 1) := hk_max (k + 1) (Nat.lt_succ_self k)
  -- Case k = 0: g never changes sign
  by_cases hk0 : k = 0
  · subst hk0
    by_cases hpos : ∃ x, 0 < g x
    · obtain ⟨x₀, hx₀⟩ := hpos
      refine ⟨0, hk_lt, 1, Or.inl rfl, Fin.elim0, fun i => Fin.elim0 i, fun t _ => ?_⟩
      simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, pow_zero, mul_one, one_mul]
      by_contra hlt
      push Not at hlt
      rcases lt_trichotomy t x₀ with htx | rfl | hxt
      · refine hnot_succ ⟨![t, x₀], ?_, ?_⟩
        · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
        · intro i; fin_cases i; simp [Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith
      · linarith
      · refine hnot_succ ⟨![x₀, t], ?_, ?_⟩
        · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
        · intro i; fin_cases i; simp [Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith
    · push Not at hpos
      refine ⟨0, hk_lt, -1, Or.inr rfl, Fin.elim0, fun i => Fin.elim0 i, fun t _ => ?_⟩
      simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, pow_zero, mul_one, neg_mul, one_mul]
      linarith [hpos t]
  -- Case k >= 1
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
  obtain ⟨v, hv_mono, hv_sign⟩ := hk_alt
  have hv0_ne : g (v 0) ≠ 0 := by
    have h0 := hv_sign ⟨0, hk_pos⟩
    have hv0_eq : (⟨0, hk_pos⟩ : Fin k).castSucc = 0 := rfl
    intro hzero; rw [hv0_eq, hzero, zero_mul] at h0; exact lt_irrefl 0 h0
  let ε : ℝ := if 0 < g (v 0) then 1 else -1
  have hε_cases : ε = 1 ∨ ε = -1 := by dsimp [ε]; split_ifs <;> simp
  have hε_v0 : 0 < ε * g (v 0) := by
    dsimp [ε]
    split_ifs with h
    · linarith
    · have : g (v 0) < 0 := lt_of_le_of_ne (not_lt.mp h) hv0_ne
      nlinarith
  let S : ℕ → Set ℝ := fun j => {x | hasAltUpTo g j x}
  have hS_ne : ∀ j : Fin k, (S (j.1 + 1)).Nonempty := by
    intro j
    refine ⟨v ⟨j.1 + 1, by omega⟩, fun i => v ⟨i.1, by omega⟩,
      fun a b hab => hv_mono (by simpa using hab),
      fun i => hv_mono.monotone (by show i.1 ≤ j.1 + 1; omega),
      fun i => ?_⟩
    dsimp only
    have h1 : (⟨i.castSucc.1, by omega⟩ : Fin (k + 1)) = (⟨i.1, by omega⟩ : Fin k).castSucc := by ext; rfl
    have h2 : (⟨i.succ.1, by omega⟩ : Fin (k + 1)) = (⟨i.1, by omega⟩ : Fin k).succ := by ext; rfl
    rw [h1, h2]
    exact hv_sign ⟨i.1, by omega⟩
  have hS_bdd : ∀ j : Fin k, BddBelow (S (j.1 + 1)) := by
    intro j
    refine ⟨v 0, fun x hx => ?_⟩
    by_contra hlt
    push Not at hlt
    rcases hx with ⟨u, hu_mono, hu_le, hu_sign⟩
    have h0 := hu_sign ⟨0, Nat.succ_pos j.1⟩
    have hu0_eq : (⟨0, Nat.succ_pos j.1⟩ : Fin (j.1 + 1)).castSucc = 0 := rfl
    have hu1_eq : (⟨0, Nat.succ_pos j.1⟩ : Fin (j.1 + 1)).succ = ⟨1, by omega⟩ := rfl
    rw [hu0_eq, hu1_eq] at h0
    have hu1_lt : u ⟨1, by omega⟩ < v 0 := lt_of_le_of_lt (hu_le ⟨1, by omega⟩) hlt
    have hu0_lt : u 0 < u ⟨1, by omega⟩ := hu_mono (show (0 : Fin (j.1 + 2)) < ⟨1, by omega⟩ from Nat.zero_lt_one)
    -- Either g(u 0) * g(v 0) < 0 or g(u 1) * g(v 0) < 0
    have hpick : ∃ w < v 0, g w * g (v 0) < 0 := by
      rcases lt_or_gt_of_ne (by intro h; rw [h, zero_mul] at h0; exact lt_irrefl 0 h0 : g (u 0) ≠ 0) with hneg | hpos
      · have hpos1 : 0 < g (u ⟨1, by omega⟩) := by nlinarith
        rcases lt_or_gt_of_ne hv0_ne with hv_neg | hv_pos
        · exact ⟨u ⟨1, by omega⟩, hu1_lt, by nlinarith⟩
        · exact ⟨u 0, hu0_lt.trans hu1_lt, by nlinarith⟩
      · have hneg1 : g (u ⟨1, by omega⟩) < 0 := by nlinarith
        rcases lt_or_gt_of_ne hv0_ne with hv_neg | hv_pos
        · exact ⟨u 0, hu0_lt.trans hu1_lt, by nlinarith⟩
        · exact ⟨u ⟨1, by omega⟩, hu1_lt, by nlinarith⟩
    obtain ⟨w, hw_lt, hw_sign⟩ := hpick
    refine hnot_succ ⟨Fin.cons w v, ?_, ?_⟩
    · intro a b hab
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => exact absurd hab (lt_irrefl _)
        | succ b' => simpa using lt_of_lt_of_le hw_lt (hv_mono.monotone (Fin.zero_le b'))
      | succ a' =>
        cases b using Fin.cases with
        | zero => exact absurd hab (Fin.not_lt_zero _)
        | succ b' => simpa using hv_mono (Fin.succ_lt_succ_iff.mp hab)
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hw_sign
      | succ i' => simpa using hv_sign i'
  let b : Fin k → ℝ := fun j => sInf (S (j.1 + 1))
  -- Any x > b j lies in S (j.1 + 1) because S is upward-closed
  have hmem_of_gt : ∀ (j : Fin k) {x : ℝ}, b j < x → hasAltUpTo g (j.1 + 1) x := by
    intro j x hx
    obtain ⟨y, hyS, hy_lt⟩ := exists_lt_of_csInf_lt (hS_ne j) hx
    rcases hyS with ⟨u, hu_mono, hu_le, hu_sign⟩
    exact ⟨u, hu_mono, fun i => (hu_le i).trans hy_lt.le, hu_sign⟩
  -- For any t < b 0, ε * g t >= 0
  have hleft : ∀ t : ℝ, t < b ⟨0, hk_pos⟩ → 0 ≤ ε * g t := by
    intro t ht
    by_contra hlt
    push Not at hlt
    have hgt_opp : g t * g (v 0) < 0 := by
      rcases hε_cases with h1 | h1 <;> rw [h1] at hlt hε_v0 <;> nlinarith
    rcases lt_trichotomy t (v 0) with htv | rfl | hvt
    · refine hnot_succ ⟨Fin.cons t v, ?_, ?_⟩
      · intro a b' hab
        cases a using Fin.cases with
        | zero =>
          cases b' using Fin.cases with
          | zero => exact absurd hab (lt_irrefl _)
          | succ j => simpa using lt_of_lt_of_le htv (hv_mono.monotone (Fin.zero_le j))
        | succ i =>
          cases b' using Fin.cases with
          | zero => exact absurd hab (Fin.not_lt_zero _)
          | succ j => simpa using hv_mono (Fin.succ_lt_succ_iff.mp hab)
      · intro i
        cases i using Fin.cases with
        | zero => simpa using hgt_opp
        | succ i' => simpa using hv_sign i'
    · linarith
    · have htS : t ∈ S 1 := by
        refine ⟨![v 0, t], ?_, ?_, ?_⟩
        · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
        · intro i; fin_cases i; exact hvt.le; exact le_refl t
        · intro i; fin_cases i; simpa [mul_comm] using hgt_opp
      exact absurd (csInf_le (hS_bdd ⟨0, hk_pos⟩) htS) (not_le_of_gt ht)
  -- StrictMono b: if b j = b (j+1), then arbitrarily high alternations pile up right of b j
  have hb_mono : StrictMono b := by
    have hstep_lt : ∀ (j : Fin k) (hj : j.1 + 1 < k), b j < b ⟨j.1 + 1, hj⟩ := by
      intro j hj
      have hle : b j ≤ b ⟨j.1 + 1, hj⟩ := by
        apply le_csInf (hS_ne ⟨j.1 + 1, hj⟩)
        intro x hx
        rcases hx with ⟨u, hu_mono, hu_le, hu_sign⟩
        apply csInf_le (hS_bdd j)
        exact ⟨fun i => u i.castSucc, fun a b' hab => hu_mono (Fin.castSucc_lt_castSucc_iff.mpr hab),
          fun i => hu_le i.castSucc, fun i => hu_sign i.castSucc⟩
      refine lt_of_le_of_ne hle fun heq => ?_
      -- First show g (b j) = 0
      have hgb0 : g (b j) = 0 := by
        by_contra hne
        have hopen : IsOpen {y : ℝ | g (b j) * g y > 0} :=
          isOpen_lt continuous_const (continuous_const.mul hg)
        have hmem0 : b j ∈ {y : ℝ | g (b j) * g y > 0} := by
          simp only [Set.mem_setOf_eq]; exact mul_self_pos.mpr hne
        obtain ⟨η, hη_pos, hη_sub⟩ := Metric.isOpen_iff.mp hopen (b j) hmem0
        have hhas : hasAltUpTo g (j.1 + 2) (b j + η / 2) :=
          hmem_of_gt ⟨j.1 + 1, hj⟩ (show b ⟨j.1 + 1, hj⟩ < b j + η / 2 by linarith)
        rcases hhas with ⟨u, hu_mono, hu_le, hu_sign⟩
        have huj_ge : b j ≤ u ⟨j.1 + 1, by omega⟩ := by
          apply csInf_le (hS_bdd j)
          exact ⟨fun i => u i.castSucc, fun a b' hab => hu_mono (Fin.castSucc_lt_castSucc_iff.mpr hab),
            fun i => hu_mono.monotone (by show i.1 ≤ j.1 + 1; omega),
            fun i => hu_sign i.castSucc⟩
        have hu12 : u ⟨j.1 + 1, by omega⟩ < u ⟨j.1 + 2, by omega⟩ :=
          hu_mono (Fin.mk_lt_mk.mpr (by omega))
        have hu2_le : u ⟨j.1 + 2, by omega⟩ ≤ b j + η / 2 := hu_le ⟨j.1 + 2, by omega⟩
        have hu1_in : u ⟨j.1 + 1, by omega⟩ ∈ Metric.ball (b j) η := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith
        have hu2_in : u ⟨j.1 + 2, by omega⟩ ∈ Metric.ball (b j) η := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith
        have hs1 : g (b j) * g (u ⟨j.1 + 1, by omega⟩) > 0 := hη_sub hu1_in
        have hs2 : g (b j) * g (u ⟨j.1 + 2, by omega⟩) > 0 := hη_sub hu2_in
        have hlast := hu_sign ⟨j.1 + 1, by omega⟩
        simp only [Fin.castSucc_mk, Fin.succ_mk] at hlast
        have : (g (b j) * g (u ⟨j.1 + 1, by omega⟩)) * (g (b j) * g (u ⟨j.1 + 2, by omega⟩)) =
            (g (b j)) ^ 2 * (g (u ⟨j.1 + 1, by omega⟩) * g (u ⟨j.1 + 2, by omega⟩)) := by ring
        nlinarith [sq_pos_of_ne_zero hne]
      -- By induction on m >= j.1 + 2, for every eps > 0 there is hasAltUpTo g m (b j + eps)
      have hall : ∀ m : ℕ, j.1 + 2 ≤ m → ∀ ε' : ℝ, 0 < ε' → hasAltUpTo g m (b j + ε') := by
        intro m hm
        induction m with
        | zero => omega
        | succ m' ih =>
          intro ε' hε'
          by_cases hbase : m' + 1 = j.1 + 2
          · rw [hbase]
            exact hmem_of_gt ⟨j.1 + 1, hj⟩ (show b ⟨j.1 + 1, hj⟩ < b j + ε' by linarith)
          · have hm'_ge : j.1 + 2 ≤ m' := by omega
            have hhas : hasAltUpTo g (j.1 + 2) (b j + ε' / 2) :=
              hmem_of_gt ⟨j.1 + 1, hj⟩ (show b ⟨j.1 + 1, hj⟩ < b j + ε' / 2 by linarith)
            rcases hhas with ⟨u, hu_mono, hu_le, hu_sign⟩
            have huj_ge : b j ≤ u ⟨j.1 + 1, by omega⟩ := by
              apply csInf_le (hS_bdd j)
              exact ⟨fun i => u i.castSucc, fun a b' hab => hu_mono (Fin.castSucc_lt_castSucc_iff.mpr hab),
                fun i => hu_mono.monotone (by show i.1 ≤ j.1 + 1; omega),
                fun i => hu_sign i.castSucc⟩
            have hlast := hu_sign ⟨j.1 + 1, by omega⟩
            simp only [Fin.castSucc_mk, Fin.succ_mk] at hlast
            have huj_ne : u ⟨j.1 + 1, by omega⟩ ≠ b j := by
              intro h; rw [h, hgb0, zero_mul] at hlast; exact lt_irrefl 0 hlast
            have huj_gt : b j < u ⟨j.1 + 1, by omega⟩ := lt_of_le_of_ne huj_ge (Ne.symm huj_ne)
            have hw_has := ih hm'_ge ((u ⟨j.1 + 1, by omega⟩ - b j) / 2) (by linarith)
            rcases hw_has with ⟨w, hw_mono, hw_le, hw_sign⟩
            have hwm_lt : w (Fin.last m') < u ⟨j.1 + 1, by omega⟩ := by
              have := hw_le (Fin.last m'); linarith
            have hwm_ne : g (w (Fin.last m')) ≠ 0 := by
              have hprev := hw_sign ⟨m' - 1, by omega⟩
              intro hz
              have hlast_eq : (⟨m' - 1, by omega⟩ : Fin m').succ = Fin.last m' := by ext; simp; omega
              rw [hlast_eq, hz, mul_zero] at hprev
              exact lt_irrefl 0 hprev
            have hpick : ∃ z, w (Fin.last m') < z ∧ z ≤ b j + ε' ∧ g (w (Fin.last m')) * g z < 0 := by
              have hu2_gt : u ⟨j.1 + 1, by omega⟩ < u ⟨j.1 + 2, by omega⟩ :=
                hu_mono (Fin.mk_lt_mk.mpr (by omega))
              have hu1_le : u ⟨j.1 + 1, by omega⟩ ≤ b j + ε' := by linarith [hu_le ⟨j.1 + 1, by omega⟩]
              have hu2_le : u ⟨j.1 + 2, by omega⟩ ≤ b j + ε' := by linarith [hu_le ⟨j.1 + 2, by omega⟩]
              rcases lt_or_gt_of_ne hwm_ne with hw_neg | hw_pos
              · rcases lt_or_gt_of_ne (by intro h; rw [h, zero_mul] at hlast; exact lt_irrefl 0 hlast : g (u ⟨j.1 + 1, by omega⟩) ≠ 0) with h1 | h1
                · exact ⟨u ⟨j.1 + 2, by omega⟩, hwm_lt.trans hu2_gt, hu2_le, by nlinarith⟩
                · exact ⟨u ⟨j.1 + 1, by omega⟩, hwm_lt, hu1_le, by nlinarith⟩
              · rcases lt_or_gt_of_ne (by intro h; rw [h, zero_mul] at hlast; exact lt_irrefl 0 hlast : g (u ⟨j.1 + 1, by omega⟩) ≠ 0) with h1 | h1
                · exact ⟨u ⟨j.1 + 1, by omega⟩, hwm_lt, hu1_le, by nlinarith⟩
                · exact ⟨u ⟨j.1 + 2, by omega⟩, hwm_lt.trans hu2_gt, hu2_le, by nlinarith⟩
            obtain ⟨z, hz_gt, hz_le, hz_sign⟩ := hpick
            refine ⟨Fin.snoc w z, ?_, ?_, ?_⟩
            · intro a b' hab
              cases a using Fin.lastCases with
              | last => exact absurd hab (not_lt_of_ge (Fin.le_last _))
              | cast a' =>
                cases b' using Fin.lastCases with
                | last => simpa using lt_of_le_of_lt (hw_mono.monotone (Fin.le_last a')) hz_gt
                | cast b'' => simpa using hw_mono (Fin.castSucc_lt_castSucc_iff.mp hab)
            · intro i
              cases i using Fin.lastCases with
              | last => simpa using hz_le
              | cast i' =>
                have := hw_le i'
                have := hu_le ⟨j.1 + 1, by omega⟩
                simpa using (show w i' ≤ b j + ε' by linarith)
            · intro i
              cases i using Fin.lastCases with
              | last =>
                rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
                exact hz_sign
              | cast i' =>
                have h1 : (Fin.castSucc i').castSucc = (i'.castSucc).castSucc := rfl
                have h2 : (Fin.castSucc i').succ = (i'.succ).castSucc := by ext; rfl
                rw [h1, Fin.snoc_castSucc, h2, Fin.snoc_castSucc]
                exact hw_sign i'
      obtain ⟨w, hw_mono, _, hw_sign⟩ := hall (k + 1) (by omega) 1 zero_lt_one
      exact hnot_succ ⟨w, hw_mono, hw_sign⟩
    intro a₁ a₂ hlt
    have hgo : ∀ m (hm : m < k), a₁.1 < m → b a₁ < b ⟨m, hm⟩ := by
      intro m
      induction m with
      | zero => intro _ h0; omega
      | succ m' ih =>
        intro hm hlt'
        by_cases heq : a₁.1 = m'
        · have hstep := hstep_lt a₁ (by omega)
          convert hstep using 2; ext; simp [heq]
        · exact (ih (by omega) (by omega)).trans (hstep_lt ⟨m', by omega⟩ hm)
    exact hgo a₂.1 a₂.2 hlt
  -- Now prove the alternating sign inequality for all t not in range b
  refine ⟨k, hk_lt, ε, hε_cases, b, hb_mono, fun t ht_ne => ?_⟩
  set r := (Finset.univ.filter fun j : Fin k => b j < t).card
  -- Characterize r: b j < t <-> j.1 < r
  have hr_le : r ≤ k := (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
  have hlt_iff : ∀ j : Fin k, b j < t ↔ j.1 < r := by
    have hdown : ∀ j₁ j₂ : Fin k, j₁ ≤ j₂ → b j₂ < t → b j₁ < t := fun j₁ j₂ hle hlt =>
      lt_of_le_of_lt (hb_mono.monotone hle) hlt
    have hset : (Finset.univ.filter fun j : Fin k => b j < t) =
        Finset.univ.filter fun j : Fin k => j.1 < r := by
      by_cases hr0 : r = 0
      · have hempty := Finset.card_eq_zero.mp hr0
        rw [hempty]
        ext j; simp [hr0]
      · have hsub : ∀ j : Fin k, b j < t → j.1 < r := by
          intro j hj
          have hIic : (Finset.univ.filter fun i : Fin k => i.1 ≤ j.1) ⊆
              Finset.univ.filter fun i : Fin k => b i < t := by
            intro i hi
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdown i j (Finset.mem_filter.mp hi).2 hj⟩
          have hcard := Finset.card_le_card hIic
          have hcard_l : (Finset.univ.filter fun i : Fin k => i.1 ≤ j.1).card = j.1 + 1 := by
            have heq : (Finset.univ.filter fun i : Fin k => i.1 ≤ j.1) =
                (Finset.range (j.1 + 1)).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Subtype.exists, Finset.mem_range]
              constructor
              · intro hi; exact ⟨i.1, by omega, rfl⟩
              · rintro ⟨a, ha, hia⟩; have := congrArg Fin.val hia; dsimp at this; omega
            rw [heq, Finset.card_image_of_injective _ (fun x y hxy => Subtype.ext (congrArg Fin.val hxy)),
              Finset.card_attach, Finset.card_range]
          omega
        exact Finset.eq_of_subset_of_card_le
          (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, hsub j (Finset.mem_filter.mp hj).2⟩)
          (by
            have hcard_r : (Finset.univ.filter fun j : Fin k => j.1 < r).card = r := by
              have heq : (Finset.univ.filter fun j : Fin k => j.1 < r) =
                  (Finset.range r).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
                ext i
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                  Finset.mem_attach, Subtype.exists, Finset.mem_range]
                constructor
                · intro hi; exact ⟨i.1, hi, rfl⟩
                · rintro ⟨a, ha, hia⟩; rw [← hia]; exact ha
              rw [heq, Finset.card_image_of_injective _ (fun x y hxy => Subtype.ext (congrArg Fin.val hxy)),
                Finset.card_attach, Finset.card_range]
            rw [hcard_r])
    intro j
    have := Finset.ext_iff.mp hset j
    simpa using this
  -- If r = 0, t < b 0 and we already proved hleft
  by_cases hr0 : r = 0
  · rw [hr0, pow_zero, mul_one]
    have hnot_lt : ¬ b ⟨0, hk_pos⟩ < t := by
      rw [hlt_iff ⟨0, hk_pos⟩]; omega
    exact hleft t (lt_of_le_of_ne (not_lt.mp hnot_lt) (ht_ne ⟨0, hk_pos⟩))
  -- Case 1 <= r <= k
  have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
  have hrm1 : r - 1 < k := by omega
  have hb_prev : b ⟨r - 1, hrm1⟩ < t := (hlt_iff ⟨r - 1, hrm1⟩).mpr (by change r - 1 < r; omega)
  have hhas_r : hasAltUpTo g r ((b ⟨r - 1, hrm1⟩ + t) / 2) := by
    have := hmem_of_gt ⟨r - 1, hrm1⟩ (show b ⟨r - 1, hrm1⟩ < (b ⟨r - 1, hrm1⟩ + t) / 2 by linarith)
    simpa [Nat.sub_add_cancel hr_pos] using this
  rcases hhas_r with ⟨w, hw_mono, hw_le, hw_sign⟩
  -- Every witness w of hasAltUpTo g r strictly < t has ε * g (w 0) > 0, else we get an (r+1)-alternation < t!
  have hw0_pos : 0 < ε * g (w 0) := by
    by_contra hle
    push Not at hle
    have hw0_ne : g (w 0) ≠ 0 := by
      have h0 := hw_sign ⟨0, hr_pos⟩
      have hw0_eq : (⟨0, hr_pos⟩ : Fin r).castSucc = 0 := rfl
      intro hz; rw [hw0_eq, hz, zero_mul] at h0; exact lt_irrefl 0 h0
    have hw0_neg : ε * g (w 0) < 0 := lt_of_le_of_ne hle (by
      rcases hε_cases with h1 | h1 <;> simp [h1, hw0_ne])
    -- Therefore w 0 cannot be < b 0 (by hleft), and cannot be = b 0 (by continuity + hleft)
    have hb0_lt : b ⟨0, hk_pos⟩ < w 0 := by
      by_contra hnot
      push Not at hnot
      rcases lt_or_eq_of_le hnot with hlt | heq
      · linarith [hleft (w 0) hlt]
      · have hopen : IsOpen {y : ℝ | ε * g y < 0} :=
          isOpen_lt (continuous_const.mul hg) continuous_const
        obtain ⟨η, hη_pos, hη_sub⟩ := Metric.isOpen_iff.mp hopen (w 0) hw0_neg
        have hlt_b : w 0 - η / 2 < b ⟨0, hk_pos⟩ := by linarith
        have hmem_ball : w 0 - η / 2 ∈ Metric.ball (w 0) η := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
        have hneg_ball : ε * g (w 0 - η / 2) < 0 := hη_sub hmem_ball
        linarith [hleft (w 0 - η / 2) hlt_b]
    -- Since b 0 < w 0, there is a 1-alternation y0 < y1 < w 0, so one of y0, y1 has ε * g > 0!
    obtain ⟨y, hy_mono, hy_le, hy_sign⟩ :=
      hmem_of_gt ⟨0, hk_pos⟩ (show b ⟨0, hk_pos⟩ < (b ⟨0, hk_pos⟩ + w 0) / 2 by linarith)
    have hy01 := hy_sign 0
    have hy0_eq : (0 : Fin 1).castSucc = 0 := rfl
    have hy1_eq : (0 : Fin 1).succ = 1 := rfl
    rw [hy0_eq, hy1_eq] at hy01
    have hy1_lt : y 1 < w 0 := by linarith [hy_le 1]
    have hy0_lt : y 0 < w 0 := (hy_mono (by decide : (0 : Fin 2) < 1)).trans hy1_lt
    have hpick : ∃ z < w 0, g z * g (w 0) < 0 := by
      have hg0_ne : g (y 0) ≠ 0 := fun h => by rw [h, zero_mul] at hy01; exact lt_irrefl 0 hy01
      rcases lt_or_gt_of_ne hg0_ne with h0 | h0
      · have h1 : 0 < g (y 1) := by nlinarith
        rcases lt_or_gt_of_ne hw0_ne with hw | hw
        · exact ⟨y 1, hy1_lt, by nlinarith⟩
        · exact ⟨y 0, hy0_lt, by nlinarith⟩
      · have h1 : g (y 1) < 0 := by nlinarith
        rcases lt_or_gt_of_ne hw0_ne with hw | hw
        · exact ⟨y 0, hy0_lt, by nlinarith⟩
        · exact ⟨y 1, hy1_lt, by nlinarith⟩
    obtain ⟨z, hz_lt, hz_sign⟩ := hpick
    have hplus : hasAltUpTo g (r + 1) ((b ⟨r - 1, hrm1⟩ + t) / 2) := by
      refine ⟨Fin.cons z w, ?_, ?_, ?_⟩
      · intro a b' hab
        cases a using Fin.cases with
        | zero =>
          cases b' using Fin.cases with
          | zero => exact absurd hab (lt_irrefl _)
          | succ j => simpa using lt_of_lt_of_le hz_lt (hw_mono.monotone (Fin.zero_le j))
        | succ i =>
          cases b' using Fin.cases with
          | zero => exact absurd hab (Fin.not_lt_zero _)
          | succ j => simpa using hw_mono (Fin.succ_lt_succ_iff.mp hab)
      · intro i
        cases i using Fin.cases with
        | zero => simpa using hz_lt.le.trans (hw_le 0)
        | succ i' => simpa using hw_le i'
      · intro i
        cases i using Fin.cases with
        | zero => simpa using hz_sign
        | succ i' => simpa using hw_sign i'
    by_cases hrk : r < k
    · have hbr_le : b ⟨r, hrk⟩ ≤ (b ⟨r - 1, hrm1⟩ + t) / 2 := csInf_le (hS_bdd ⟨r, hrk⟩) hplus
      have hbr_ge : ¬ b ⟨r, hrk⟩ < t := by rw [hlt_iff ⟨r, hrk⟩]; change ¬ r < r; exact lt_irrefl r
      linarith
    · have heqk : r = k := by omega
      rcases hplus with ⟨u', hu'_mono, _, hu'_sign⟩
      exact hnot_succ (heqk ▸ ⟨u', hu'_mono, hu'_sign⟩)
  -- From ε * g (w 0) > 0 and alternating signs along w, ε * (-1)^r * g (w (Fin.last r)) > 0
  have hwr_pos : 0 < ε * (-1 : ℝ) ^ r * g (w (Fin.last r)) := by
    have hwalk : ∀ j : Fin (r + 1), 0 < ε * (-1 : ℝ) ^ j.1 * g (w j) := by
      intro j
      induction j using Fin.induction with
      | zero => simpa using hw0_pos
      | succ i ih =>
        have hstep := hw_sign i
        have hsq : ((-1 : ℝ) ^ i.1) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have hε2 : ε ^ 2 = 1 := by rcases hε_cases with h | h <;> rw [h] <;> norm_num
        have hmul : (ε * (-1 : ℝ) ^ i.1 * g (w i.castSucc)) *
            (ε * (-1 : ℝ) ^ (i.1 + 1) * g (w i.succ)) =
            -(ε ^ 2 * ((-1 : ℝ) ^ i.1) ^ 2) * (g (w i.castSucc) * g (w i.succ)) := by
          rw [pow_succ]; ring
        rw [hε2, hsq, mul_one] at hmul
        simp only [Fin.val_castSucc] at ih
        simp only [Fin.val_succ]
        exact pos_of_mul_pos_right (by linarith) ih.le
    simpa using hwalk (Fin.last r)
  -- Now if ε * (-1)^r * g t < 0, appending t to w gives an (r+1)-alternation <= t!
  by_contra hlt_t
  push Not at hlt_t
  have hwt_lt : w (Fin.last r) < t := by linarith [hw_le (Fin.last r)]
  have hwt_opp : g (w (Fin.last r)) * g t < 0 := by
    have hmul : (ε * (-1 : ℝ) ^ r * g (w (Fin.last r))) * (ε * (-1 : ℝ) ^ r * g t) =
        (ε * (-1 : ℝ) ^ r) ^ 2 * (g (w (Fin.last r)) * g t) := by ring
    have hsq : (ε * (-1 : ℝ) ^ r) ^ 2 = 1 := by
      rw [mul_pow, ← pow_mul, mul_comm r 2, pow_mul]
      rcases hε_cases with h | h <;> rw [h] <;> norm_num
    rw [hsq, one_mul] at hmul
    nlinarith
  have hplus_t : hasAltUpTo g (r + 1) t := by
    refine ⟨Fin.snoc w t, ?_, ?_, ?_⟩
    · intro a b' hab
      cases a using Fin.lastCases with
      | last => exact absurd hab (not_lt_of_ge (Fin.le_last _))
      | cast a' =>
        cases b' using Fin.lastCases with
        | last => simpa using lt_of_le_of_lt (hw_mono.monotone (Fin.le_last a')) hwt_lt
        | cast b'' => simpa using hw_mono (Fin.castSucc_lt_castSucc_iff.mp hab)
    · intro i
      cases i using Fin.lastCases with
      | last => simp
      | cast i' => simpa using (hw_le i').trans (by linarith)
    · intro i
      cases i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
        exact hwt_opp
      | cast i' =>
        have h1 : (Fin.castSucc i').castSucc = (i'.castSucc).castSucc := rfl
        have h2 : (Fin.castSucc i').succ = (i'.succ).castSucc := by ext; rfl
        rw [h1, Fin.snoc_castSucc, h2, Fin.snoc_castSucc]
        exact hw_sign i'
  by_cases hrk : r < k
  · have hbr_le : b ⟨r, hrk⟩ ≤ t := csInf_le (hS_bdd ⟨r, hrk⟩) hplus_t
    have hbr_ge : ¬ b ⟨r, hrk⟩ < t := by rw [hlt_iff ⟨r, hrk⟩]; change ¬ r < r; exact lt_irrefl r
    exact ht_ne ⟨r, hrk⟩ (le_antisymm (not_lt.mp hbr_ge) hbr_le)
  · have heqk : r = k := by omega
    rcases hplus_t with ⟨u', hu'_mono, _, hu'_sign⟩
    exact hnot_succ (heqk ▸ ⟨u', hu'_mono, hu'_sign⟩)

private lemma det_insert_sign {k : ℕ} (v : Fin (k + 1) → ℝ) (b : Fin k → ℝ)
    (hv : StrictMono v) (hb : StrictMono b) (t : ℝ) (ht : ∀ j : Fin k, t ≠ b j) :
    let r := (Finset.univ.filter fun j : Fin k => b j < t).card
    0 < (-1 : ℝ) ^ r *
      (Matrix.of fun i j : Fin (k + 1) =>
        Real.exp (v j * (Fin.cases t b i))).det := by
  intro r
  -- Construct sorted Fin (k + 1) -> ℝ inserting t at position r
  have hr_le : r ≤ k := (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
  let rFin : Fin (k + 1) := ⟨r, Nat.lt_succ_of_le hr_le⟩
  have hlt_iff : ∀ j : Fin k, b j < t ↔ j.1 < r := by
    have hdown : ∀ j₁ j₂ : Fin k, j₁ ≤ j₂ → b j₂ < t → b j₁ < t := fun j₁ j₂ hle hlt =>
      lt_of_le_of_lt (hb.monotone hle) hlt
    have hset : (Finset.univ.filter fun j : Fin k => b j < t) =
        Finset.univ.filter fun j : Fin k => j.1 < r := by
      have hsub : ∀ j : Fin k, b j < t → j.1 < r := by
        intro j hj
        have hIic : (Finset.univ.filter fun i : Fin k => i.1 ≤ j.1) ⊆
            Finset.univ.filter fun i : Fin k => b i < t := fun i hi =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdown i j (Finset.mem_filter.mp hi).2 hj⟩
        have hcard := Finset.card_le_card hIic
        have hcard_l : (Finset.univ.filter fun i : Fin k => i.1 ≤ j.1).card = j.1 + 1 := by
          have heq : (Finset.univ.filter fun i : Fin k => i.1 ≤ j.1) =
              (Finset.range (j.1 + 1)).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_range]
            exact ⟨fun hi => ⟨i.1, by omega, rfl⟩, fun ⟨a, ha, hia⟩ => by have := congrArg Fin.val hia; dsimp at this; omega⟩
          rw [heq, Finset.card_image_of_injective _ (fun x y hxy => Subtype.ext (congrArg Fin.val hxy)),
            Finset.card_attach, Finset.card_range]
        omega
      exact Finset.eq_of_subset_of_card_le
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, hsub j (Finset.mem_filter.mp hj).2⟩)
        (by
          have hcard_r : (Finset.univ.filter fun j : Fin k => j.1 < r).card = r := by
            have heq : (Finset.univ.filter fun j : Fin k => j.1 < r) =
                (Finset.range r).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Subtype.exists, Finset.mem_range]
              exact ⟨fun hi => ⟨i.1, hi, rfl⟩, fun ⟨a, ha, hia⟩ => by rw [← hia]; exact ha⟩
            rw [heq, Finset.card_image_of_injective _ (fun x y hxy => Subtype.ext (congrArg Fin.val hxy)),
              Finset.card_attach, Finset.card_range]
          rw [hcard_r])
    intro j
    simpa using Finset.ext_iff.mp hset j
  let s : Fin (k + 1) → ℝ := fun i => Fin.cases t b (Fin.cycleRange rFin i)
  have hs_eq_r : s rFin = t := by
    simp [s, Fin.cycleRange_self]
  have hs_lt : ∀ (i : Fin (k + 1)) (hlt : i < rFin), s i = b ⟨i.1, lt_of_lt_of_le hlt hr_le⟩ := by
    intro i hlt
    have hc : Fin.cycleRange rFin i = (⟨i.1, lt_of_lt_of_le hlt hr_le⟩ : Fin k).succ := by
      ext
      rw [Fin.cycleRange_of_lt hlt, Fin.val_add_one_of_lt (lt_of_lt_of_le hlt (Fin.le_last _))]
      rfl
    simp [s, hc]
  have hs_gt : ∀ (i : Fin (k + 1)) (hgt : rFin < i), s i = b ⟨i.1 - 1, by have := i.isLt; omega⟩ := by
    intro i hgt
    have hi_pos : 0 < i.1 := by have : r < i.1 := hgt; omega
    have hc : Fin.cycleRange rFin i = (⟨i.1 - 1, by have := i.isLt; omega⟩ : Fin k).succ := by
      ext
      rw [Fin.cycleRange_of_gt hgt]
      simp; omega
    simp [s, hc]
  have hs_mono : StrictMono s := by
    intro i₁ i₂ hij
    rcases lt_trichotomy i₁ rFin with h1lt | rfl | h1gt
    · rw [hs_lt i₁ h1lt]
      rcases lt_trichotomy i₂ rFin with h2lt | rfl | h2gt
      · rw [hs_lt i₂ h2lt]
        exact hb (Fin.mk_lt_mk.mpr hij)
      · rw [hs_eq_r]
        exact (hlt_iff _).mpr h1lt
      · rw [hs_gt i₂ h2gt]
        apply hb
        change i₁.1 < i₂.1 - 1
        have : i₁.1 < r := h1lt
        have : r < i₂.1 := h2gt
        omega
    · rw [hs_eq_r, hs_gt i₂ hij]
      have hnot : ¬ b ⟨i₂.1 - 1, by have := i₂.isLt; omega⟩ < t := by
        rw [hlt_iff]
        have : r < i₂.1 := hij
        change ¬ i₂.1 - 1 < r
        omega
      exact lt_of_le_of_ne (not_lt.mp hnot) (ht _)
    · have h2gt : rFin < i₂ := h1gt.trans hij
      rw [hs_gt i₁ h1gt, hs_gt i₂ h2gt]
      apply hb
      change i₁.1 - 1 < i₂.1 - 1
      have : r < i₁.1 := h1gt
      have : i₁.1 < i₂.1 := hij
      omega
  -- Compare det of sorted matrix with det of original matrix via row permutation Fin.cycleRange rFin
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    Matrix.of fun i j => Real.exp (v j * Fin.cases t b i)
  have hM_perm : (M.submatrix (Fin.cycleRange rFin) id).det =
      (Equiv.Perm.sign (Fin.cycleRange rFin) : ℝ) * M.det := by
    rw [← Matrix.det_transpose (M.submatrix (Fin.cycleRange rFin) id), Matrix.transpose_submatrix,
      Matrix.det_permute', Matrix.det_transpose]
  have hpos_sorted : 0 < (M.submatrix (Fin.cycleRange rFin) id).det := by
    have htr : (M.submatrix (Fin.cycleRange rFin) id).det =
        (Matrix.of fun i j : Fin (k + 1) => Real.exp (v i * s j)).det := by
      rw [← Matrix.det_transpose]; rfl
    rw [htr]
    exact exp_vandermonde_pos (k + 1) v s hv hs_mono
  have hsign : (Equiv.Perm.sign (Fin.cycleRange rFin) : ℝ) = (-1 : ℝ) ^ r := by
    rw [Fin.sign_cycleRange]
    simp [rFin]
  rw [hsign] at hM_perm
  linarith

private lemma gaussian_variation_diminishing (g : ℝ → ℝ) (hg : Continuous g)
    (hint : ∀ u : ℝ, Integrable (fun x : ℝ => g (u + x)) gaussian)
    (n : ℕ) (halt : alternates (fun u => ∫ x : ℝ, g (u + x) ∂gaussian) n) :
    alternates g n := by
  by_contra hnot
  obtain ⟨k, hk_lt, ε, hε_cases, b, hb_mono, hsign_g⟩ := sign_partition g hg n hnot
  obtain ⟨u, hu_mono, hu_sign⟩ := halt
  -- Define H(x) = ∫ t, (g t * exp(-t^2)) * exp(2 * x * t) = sqrt(pi) * exp(x^2) * ∫ y, g(x + y) d(gaussian)
  let G : ℝ → ℝ := fun x => ∫ y : ℝ, g (x + y) ∂gaussian
  let H : ℝ → ℝ := fun x => ∫ t : ℝ, g t * Real.exp (-t ^ 2) * Real.exp (2 * x * t)
  have hH_eq : ∀ x : ℝ, H x = Real.sqrt Real.pi * Real.exp (x ^ 2) * G x := by
    intro x
    have hG : G x = (Real.sqrt Real.pi)⁻¹ * ∫ t : ℝ, Real.exp (-(t - x) ^ 2) * g t := by
      dsimp only [G]
      rw [integral_gaussian_eq]
      congr 1
      have hshift := integral_add_left_eq_self (μ := volume) (fun t : ℝ => Real.exp (-(t - x) ^ 2) * g t) x
      simpa [add_sub_cancel_left] using hshift
    rw [hG]
    have hne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hmul : Real.sqrt Real.pi * Real.exp (x ^ 2) * ((Real.sqrt Real.pi)⁻¹ * ∫ t : ℝ, Real.exp (-(t - x) ^ 2) * g t) =
        ∫ t : ℝ, Real.exp (x ^ 2) * (Real.exp (-(t - x) ^ 2) * g t) := by
      rw [integral_const_mul]
      field_simp [hne]
    rw [hmul]
    dsimp only [H]
    congr 1; ext t
    rw [← mul_assoc, ← Real.exp_add]
    have hexp : x ^ 2 + -(t - x) ^ 2 = -t ^ 2 + 2 * x * t := by ring
    rw [hexp, Real.exp_add]
    ring
  have hH_int : ∀ x : ℝ, Integrable (fun t : ℝ => g t * Real.exp (-t ^ 2) * Real.exp (2 * x * t)) volume := by
    intro x
    have hi' : Integrable (fun y : ℝ => g (x + y) * Real.exp (-y ^ 2)) volume :=
      integrable_gaussian_iff.mp (hint x)
    have hshift2 : Integrable (fun t : ℝ => g t * Real.exp (-(t - x) ^ 2)) volume := by
      have hs := hi'.comp_sub_right x
      simpa [add_sub_cancel] using hs
    have heq3 : (fun t : ℝ => g t * Real.exp (-t ^ 2) * Real.exp (2 * x * t)) =
        fun t => Real.exp (x ^ 2) * (g t * Real.exp (-(t - x) ^ 2)) := by
      ext t
      calc g t * Real.exp (-t ^ 2) * Real.exp (2 * x * t)
          = g t * Real.exp (-t ^ 2 + 2 * x * t) := by rw [mul_assoc, ← Real.exp_add]
        _ = g t * Real.exp (x ^ 2 + -(t - x) ^ 2) := by congr 2; ring
        _ = Real.exp (x ^ 2) * (g t * Real.exp (-(t - x) ^ 2)) := by rw [Real.exp_add]; ring
    rw [heq3]
    exact hshift2.const_mul _
  -- Check signs of H (u 0) and H (u 1) (both exist since k < n => 1 <= n)
  have hn1 : 1 ≤ n := by omega
  have hH_sign : ∀ i : Fin n, H (u i.castSucc) * H (u i.succ) < 0 := by
    intro i
    rw [hH_eq, hH_eq]
    have hpos1 : 0 < Real.sqrt Real.pi * Real.exp (u i.castSucc ^ 2) :=
      mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.exp_pos _)
    have hpos2 : 0 < Real.sqrt Real.pi * Real.exp (u i.succ ^ 2) :=
      mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.exp_pos _)
    have hG := hu_sign i
    have : (Real.sqrt Real.pi * Real.exp (u i.castSucc ^ 2) * G (u i.castSucc)) *
        (Real.sqrt Real.pi * Real.exp (u i.succ ^ 2) * G (u i.succ)) =
        (Real.sqrt Real.pi * Real.exp (u i.castSucc ^ 2) * (Real.sqrt Real.pi * Real.exp (u i.succ ^ 2))) *
        (G (u i.castSucc) * G (u i.succ)) := by ring
    rw [this]
    exact mul_neg_of_pos_of_neg (mul_pos hpos1 hpos2) hG
  have hH0_ne : H (u 0) ≠ 0 := by
    have h0 := hH_sign ⟨0, hn1⟩
    have h0eq : (⟨0, hn1⟩ : Fin n).castSucc = 0 := rfl
    intro hz; rw [h0eq, hz, zero_mul] at h0; exact lt_irrefl 0 h0
  -- Choose shift s0 ∈ {0, 1} so that ε * H (u s0) < 0!
  have hchoose : ∃ (s0 : ℕ) (hs0 : s0 ≤ 1), ε * H (u ⟨s0, by omega⟩) < 0 := by
    by_cases hneg : ε * H (u 0) < 0
    · exact ⟨0, by omega, hneg⟩
    · have hpos0 : 0 < ε * H (u 0) := lt_of_le_of_ne (not_lt.mp hneg) (by
        intro hz; apply hH0_ne; rcases hε_cases with h | h <;> rw [h] at hz <;> linarith)
      have h01 := hH_sign ⟨0, hn1⟩
      have h0eq : (⟨0, hn1⟩ : Fin n).castSucc = 0 := rfl
      have h1eq : (⟨0, hn1⟩ : Fin n).succ = ⟨1, by omega⟩ := rfl
      rw [h0eq, h1eq] at h01
      refine ⟨1, le_refl 1, ?_⟩
      rcases hε_cases with h | h <;> rw [h] at hpos0 ⊢ <;> nlinarith
  obtain ⟨s0, hs0_le, hs0_neg⟩ := hchoose
  -- Define w : Fin (k + 1) → ℝ := fun j => u (s0 + j)
  let w : Fin (k + 1) → ℝ := fun j => u ⟨s0 + j.1, by omega⟩
  have hw_mono : StrictMono w := fun i j hij => hu_mono (Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hij s0))
  have hw_alt : ∀ j : Fin (k + 1), ε * (-1 : ℝ) ^ j.1 * H (w j) < 0 := by
    intro j
    induction j using Fin.induction with
    | zero => simpa [w] using hs0_neg
    | succ i ih =>
      have hstep : H (w i.castSucc) * H (w i.succ) < 0 := by
        have h1 : (⟨s0 + i.castSucc.1, by omega⟩ : Fin (n + 1)) = (⟨s0 + i.1, by omega⟩ : Fin n).castSucc := by ext; rfl
        have h2 : (⟨s0 + i.succ.1, by omega⟩ : Fin (n + 1)) = (⟨s0 + i.1, by omega⟩ : Fin n).succ := by ext; simp [Nat.add_assoc]
        dsimp only [w]
        rw [h1, h2]
        exact hH_sign ⟨s0 + i.1, by omega⟩
      have hε2 : ε ^ 2 = 1 := by rcases hε_cases with h | h <;> rw [h] <;> norm_num
      have hsq : ((-1 : ℝ) ^ i.1) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hmul : (ε * (-1 : ℝ) ^ i.1 * H (w i.castSucc)) *
          (ε * (-1 : ℝ) ^ (i.1 + 1) * H (w i.succ)) =
          -(ε ^ 2 * ((-1 : ℝ) ^ i.1) ^ 2) * (H (w i.castSucc) * H (w i.succ)) := by
        rw [pow_succ]; ring
      rw [hε2, hsq, mul_one] at hmul
      simp only [Fin.val_castSucc] at ih
      simp only [Fin.val_succ]
      by_contra hge
      push Not at hge
      have hnp : (ε * (-1 : ℝ) ^ i.1 * H (w i.castSucc)) *
          (ε * (-1 : ℝ) ^ (i.1 + 1) * H (w i.succ)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg ih.le hge
      linarith
  -- Construct test function P(t) = det(exp(2 * w j * (Fin.cases t b i)))
  let v : Fin (k + 1) → ℝ := fun j => 2 * w j
  have hv_mono : StrictMono v := fun i j hij => by dsimp [v]; linarith [hw_mono hij]
  let D_cof : Fin (k + 1) → ℝ := fun j =>
    (Matrix.of fun i r : Fin k => Real.exp (v (j.succAbove r) * b i)).det
  have hD_pos : ∀ j : Fin (k + 1), 0 < D_cof j := by
    intro j
    have htr : D_cof j = (Matrix.of fun r i : Fin k => Real.exp (v (j.succAbove r) * b i)).det := by
      rw [← Matrix.det_transpose]; rfl
    rw [htr]
    exact exp_vandermonde_pos k (fun r => v (j.succAbove r)) b
      (fun a c hac => hv_mono (Fin.succAbove_lt_succAbove_iff.mpr hac)) hb_mono
  let P : ℝ → ℝ := fun t => (Matrix.of fun i j : Fin (k + 1) => Real.exp (v j * Fin.cases t b i)).det
  have hP_exp : ∀ t : ℝ, P t = ∑ j : Fin (k + 1), (-1 : ℝ) ^ j.1 * D_cof j * Real.exp (2 * w j * t) := by
    intro t
    dsimp only [P]
    rw [Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [D_cof, v, Matrix.of_apply, Fin.cases_zero, Matrix.submatrix_apply]
    have hsub : (Matrix.of fun i r : Fin (k + 1) => Real.exp (2 * w r * Fin.cases t b i)).submatrix
        Fin.succ j.succAbove = Matrix.of fun i r : Fin k => Real.exp (2 * w (j.succAbove r) * b i) := by
      ext i r; simp
    rw [hsub]; ring
  -- On one hand, ε * P(t) * g(t) * exp(-t^2) >= 0 for all t not in range b (hence a.e.), so integral >= 0
  have hint_nonneg : 0 ≤ ∫ t : ℝ, ε * P t * g t * Real.exp (-t ^ 2) := by
    apply integral_nonneg_of_ae
    have hfin : (Set.range b).Finite := Set.finite_range b
    have hnull : volume (Set.range b) = 0 := hfin.measure_zero volume
    have hae : ∀ᵐ t ∂volume, t ∉ Set.range b := by
      rw [ae_iff]
      simp only [not_not]
      exact hnull
    filter_upwards [hae] with t ht
    have ht_ne : ∀ j : Fin k, t ≠ b j := fun j h => ht ⟨j, h.symm⟩
    have hg_nn := hsign_g t ht_ne
    have hP_pos := det_insert_sign v b hv_mono hb_mono t ht_ne
    set r := (Finset.univ.filter fun j : Fin k => b j < t).card
    have hsq : ((-1 : ℝ) ^ r) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hprod : ε * P t * g t * Real.exp (-t ^ 2) =
        ((-1 : ℝ) ^ r * P t) * (ε * (-1 : ℝ) ^ r * g t) * Real.exp (-t ^ 2) := by
      have : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by rw [← sq, hsq]
      linear_combination (ε * P t * g t * Real.exp (-t ^ 2)) * (1 - this)
    rw [hprod]
    exact mul_nonneg (mul_nonneg hP_pos.le hg_nn) (Real.exp_pos _).le
  -- On the other hand, expanding P(t) gives ∑ j, D_cof j * (ε * (-1)^j * H(w j)) < 0!
  have hint_eq : ∫ t : ℝ, ε * P t * g t * Real.exp (-t ^ 2) =
      ∑ j : Fin (k + 1), D_cof j * (ε * (-1 : ℝ) ^ j.1 * H (w j)) := by
    have hfun : (fun t : ℝ => ε * P t * g t * Real.exp (-t ^ 2)) =
        fun t => ∑ j : Fin (k + 1), (D_cof j * (ε * (-1 : ℝ) ^ j.1)) *
          (g t * Real.exp (-t ^ 2) * Real.exp (2 * w j * t)) := by
      ext t
      rw [hP_exp t, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hfun, integral_finset_sum _ fun j _ => (hH_int (w j)).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
    dsimp only [H]
    ring
  have hint_neg : ∫ t : ℝ, ε * P t * g t * Real.exp (-t ^ 2) < 0 := by
    rw [hint_eq]
    have hlt := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin (k + 1))))
      Finset.univ_nonempty (f := fun j => D_cof j * (ε * (-1 : ℝ) ^ j.1 * H (w j)))
      (g := fun _ => (0 : ℝ)) (fun j _ => mul_neg_of_pos_of_neg (hD_pos j) (hw_alt j))
    simpa using hlt
  linarith

private lemma line_variation_diminishing (f : ℝ × ℝ → ℝ) (b : ℝ × ℝ) (θ : ℝ)
    (hint : ∀ u : ℝ, Integrable (fun t : ℝ × ℝ => f (point b θ (u + t.1) t.2)) (gaussian.prod gaussian))
    (hcont : Continuous (transverse f b θ)) :
    (∀ u : ℝ, heat f (point b θ u 0) = ∫ x : ℝ, transverse f b θ (u + x) ∂gaussian) ∧
    ∀ n : ℕ, alternates (fun u => heat f (point b θ u 0)) n → alternates (transverse f b θ) n := by
  have hline := heat_line_eq_transverse f b θ hint
  refine ⟨hline, fun n halt => ?_⟩
  have hint_g : ∀ u : ℝ, Integrable (fun x : ℝ => transverse f b θ (u + x)) gaussian :=
    fun u => (hint u).integral_prod_left
  have halt' : alternates (fun u => ∫ x : ℝ, transverse f b θ (u + x) ∂gaussian) n := by
    simpa only [hline] using halt
  exact gaussian_variation_diminishing _ hcont hint_g n halt'

end OMA_mo_402576

theorem OMA.solution : type_of% @OMA.S_mo_402576.main := by
  refine ⟨OMA_mo_402576.heat_polynomial_eq,
    OMA_mo_402576.isConnected_pos_polynomial,
    OMA_mo_402576.not_isConnected_pos_heat_polynomial,
    OMA_mo_402576.heat_affine_eq,
    ?_, ?_,
    OMA_mo_402576.path_alternates,
    ?_,
    OMA_mo_402576.line_variation_diminishing⟩
  · intro u₁ u₂ h
    exact congrArg Prod.snd h
  · exact Real.contDiff_sin.prodMk contDiff_id
  · intro a b c r hmono u₁ u₂ hu
    dsimp only
    rw [OMA_mo_402576.heat_affine_eq, OMA_mo_402576.heat_affine_eq]
    have h := hmono hu
    dsimp only [OMA.S_mo_402576.affine] at h ⊢
    linarith
