import OMAStatements.S_mo_363667

-- Credit: @kent234535

open scoped Real Topology
open MeasureTheory Set Filter

namespace OMA.P_mo_363667

/-! ### Section 1: Elementary integrability, differentiation, positivity at α = 2, and reduction -/

noncomputable def I (t α : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), Real.exp (-(x ^ α)) * Real.cos (x * t)

noncomputable def H (t α : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), Real.exp (-(x ^ α)) * (1 + α * x ^ α * Real.log x) * Real.cos (x * t)

lemma I_even (t α : ℝ) : I (-t) α = I t α := by
  simp only [I, mul_neg, Real.cos_neg]

lemma mul_exp_neg_le {c x : ℝ} (hc : 0 < c) (_hx : 0 ≤ x) :
    x * Real.exp (-(c * x)) ≤ 1 / c := by
  have h1 : 1 + c * x ≤ Real.exp (c * x) := by linarith [Real.add_one_le_exp (c * x)]
  have h2 : c * x ≤ Real.exp (c * x) := by linarith
  have hexp : 0 < Real.exp (c * x) := Real.exp_pos _
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ hexp hc]
  nlinarith

lemma pow_mul_exp_neg_le {n : ℕ} {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    x ^ n * Real.exp (-(c * x)) ≤ ((n : ℝ) / c) ^ n := by
  rcases n with _ | n
  · simp [Real.exp_le_one_iff.mpr (by nlinarith : -(c * x) ≤ 0)]
  · have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have h1 : x * Real.exp (-((c / (n + 1 : ℕ)) * x)) ≤ 1 / (c / (n + 1 : ℕ)) :=
      mul_exp_neg_le (div_pos hc hn) hx
    have h1' : 1 / (c / (n + 1 : ℕ)) = ((n + 1 : ℕ) : ℝ) / c := by field_simp
    rw [h1'] at h1
    have hpow := pow_le_pow_left₀ (by positivity) h1 (n + 1)
    rw [mul_pow, ← Real.exp_nat_mul] at hpow
    have heq : ((n + 1 : ℕ) : ℝ) * -((c / (n + 1 : ℕ)) * x) = -(c * x) := by
      field_simp
    rwa [heq] at hpow

lemma abs_mul_log_le_one {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    |x * Real.log x| ≤ 1 := by
  have hlog_le : Real.log x ≤ 0 := Real.log_nonpos hx0.le hx1
  rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hx0.le hlog_le)]
  have hinv : Real.log x⁻¹ ≤ x⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx0)
  rw [Real.log_inv] at hinv
  have hmul := mul_le_mul_of_nonneg_left hinv hx0.le
  rw [mul_sub, mul_inv_cancel₀ hx0.ne'] at hmul
  linarith

lemma abs_rpow_mul_log_le_one {x α : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hα : 1 ≤ α) :
    |x ^ α * Real.log x| ≤ 1 := by
  have hlog : Real.log x ≤ 0 := Real.log_nonpos hx0.le hx1
  have hrpow : x ^ α ≤ x := by
    calc x ^ α ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hx0 hx1 hα
      _ = x := Real.rpow_one x
  have h1 := abs_mul_log_le_one hx0 hx1
  rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hx0.le hlog)] at h1
  rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hx0.le α) hlog)]
  nlinarith

lemma exp_neg_mul_integrableOn {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => Real.exp (-(c * x))) (Ioi (0 : ℝ)) := by
  have h := integrableOn_exp_mul_Ioi (a := -c) (by linarith) (0 : ℝ)
  exact h.congr_fun (fun x _ => by ring_nf) measurableSet_Ioi

lemma const_mul_exp_neg_integrableOn {c : ℝ} (hc : 0 < c) (C : ℝ) :
    IntegrableOn (fun x : ℝ => C * Real.exp (-(c * x))) (Ioi (0 : ℝ)) :=
  (exp_neg_mul_integrableOn hc).const_mul C

lemma rpow_exp_bound {x α : ℝ} (hx : 0 < x) (hα1 : 1 ≤ α) :
    Real.exp (-(x ^ α)) ≤ Real.exp 1 * Real.exp (-x) := by
  by_cases hx1 : x ≤ 1
  · have h1 : Real.exp (-(x ^ α)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [Real.rpow_nonneg hx.le α])
    have h2 : 1 ≤ Real.exp 1 * Real.exp (-x) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    linarith
  · push Not at hx1
    have hxa : x ≤ x ^ α := by
      calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
        _ ≤ x ^ α := Real.rpow_le_rpow_of_exponent_le hx1.le hα1
    have h1 : Real.exp (-(x ^ α)) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
    have h2 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    nlinarith [Real.exp_pos (-x)]

lemma deriv_I_bound {x α : ℝ} (hx : 0 < x) (hα1 : 1 ≤ α) (hα2 : α ≤ 2) :
    |Real.exp (-(x ^ α)) * x ^ α * Real.log x| ≤ 300 * Real.exp (-(x / 2)) := by
  by_cases hx1 : x ≤ 1
  · have h1 := abs_rpow_mul_log_le_one hx hx1 hα1
    have h2 : Real.exp (-(x ^ α)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [Real.rpow_nonneg hx.le α])
    have h3 : |Real.exp (-(x ^ α)) * x ^ α * Real.log x| =
        Real.exp (-(x ^ α)) * |x ^ α * Real.log x| := by
      rw [mul_assoc, abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [h3]
    have h4 : Real.exp (-(x ^ α)) * |x ^ α * Real.log x| ≤ 1 := by
      nlinarith [Real.exp_pos (-(x ^ α)), abs_nonneg (x ^ α * Real.log x)]
    have h5 : Real.exp (-1) ≤ Real.exp (-(x / 2)) := Real.exp_le_exp.mpr (by linarith)
    have h6 : (1 : ℝ) ≤ 300 * Real.exp (-1) := by
      have : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      rw [Real.exp_neg]
      have hexp : 0 < Real.exp 1 := Real.exp_pos 1
      rw [← div_eq_mul_inv, one_le_div hexp]
      linarith
    linarith [mul_le_mul_of_nonneg_left h5 (by norm_num : (0 : ℝ) ≤ 300)]
  · push Not at hx1
    have hxa : x ≤ x ^ α := by
      calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
        _ ≤ x ^ α := Real.rpow_le_rpow_of_exponent_le hx1.le hα1
    have hxa2 : x ^ α ≤ x ^ (2 : ℕ) := by
      calc x ^ α ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le hα2
        _ = x ^ (2 : ℕ) := Real.rpow_two x
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1.le
    have hlogx : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx]
    rw [abs_of_nonneg (by positivity)]
    have hsplit : Real.exp (-(x ^ α)) ≤ Real.exp (-(x / 2)) * Real.exp (-(x / 2)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hpow3 : x ^ (3 : ℕ) * Real.exp (-(x / 2)) ≤ (6 : ℝ) ^ 3 := by
      have h := pow_mul_exp_neg_le (n := 3) (c := (1 : ℝ) / 2) (by norm_num) hx.le
      have h1 : (1 : ℝ) / 2 * x = x / 2 := by ring
      have h2 : ((3 : ℕ) : ℝ) / ((1 : ℝ) / 2) = 6 := by norm_num
      rwa [h1, h2] at h
    have hmul : x ^ α * Real.log x ≤ x ^ (3 : ℕ) := by
      have : x ^ (2 : ℕ) * x = x ^ (3 : ℕ) := by ring
      nlinarith [Real.rpow_nonneg hx.le α]
    have hstep1 : Real.exp (-(x ^ α)) * x ^ α * Real.log x ≤
        Real.exp (-(x / 2)) * (x ^ (3 : ℕ) * Real.exp (-(x / 2))) := by
      have : Real.exp (-(x ^ α)) * (x ^ α * Real.log x) ≤
          (Real.exp (-(x / 2)) * Real.exp (-(x / 2))) * x ^ (3 : ℕ) :=
        mul_le_mul hsplit hmul (by positivity) (by positivity)
      linarith
    have h216 : (6 : ℝ) ^ 3 ≤ 300 := by norm_num
    nlinarith [Real.exp_pos (-(x / 2))]

lemma integrableOn_I_integrand (t : ℝ) {α : ℝ} (hα : 1 ≤ α) :
    IntegrableOn (fun x : ℝ => Real.exp (-(x ^ α)) * Real.cos (x * t)) (Ioi (0 : ℝ)) := by
  have hdom : IntegrableOn (fun x : ℝ => Real.exp 1 * Real.exp (-(1 * x))) (Ioi (0 : ℝ)) :=
    const_mul_exp_neg_integrableOn (by norm_num) (Real.exp 1)
  refine hdom.mono' ?_ ?_
  · have hc1 : ContinuousOn (fun x : ℝ => -(x ^ α)) (Ioi (0 : ℝ)) :=
      (ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl (ne_of_gt hx))).neg
    exact ((Real.continuous_exp.comp_continuousOn hc1).mul
      (Real.continuous_cos.comp (continuous_id.mul continuous_const)).continuousOn).aestronglyMeasurable
      measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), one_mul]
    have hc : |Real.cos (x * t)| ≤ 1 := Real.abs_cos_le_one _
    have he := rpow_exp_bound hx hα
    nlinarith [Real.exp_pos (-(x ^ α))]

lemma integrableOn_deriv_I_integrand (t : ℝ) {α : ℝ} (hα1 : 1 ≤ α) (hα2 : α ≤ 2) :
    IntegrableOn (fun x : ℝ => -(Real.exp (-(x ^ α)) * x ^ α * Real.log x * Real.cos (x * t)))
      (Ioi (0 : ℝ)) := by
  have hdom : IntegrableOn (fun x : ℝ => 300 * Real.exp (-((1 / 2 : ℝ) * x))) (Ioi (0 : ℝ)) :=
    const_mul_exp_neg_integrableOn (by norm_num) 300
  refine hdom.mono' ?_ ?_
  · have hc1 : ContinuousOn (fun x : ℝ => x ^ α) (Ioi (0 : ℝ)) :=
      ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl (ne_of_gt hx))
    have hc2 : ContinuousOn Real.log (Ioi (0 : ℝ)) :=
      continuousOn_id.log (fun x hx => ne_of_gt hx)
    have hc3 : ContinuousOn (fun x : ℝ => Real.cos (x * t)) (Ioi (0 : ℝ)) :=
      (Real.continuous_cos.comp (continuous_id.mul continuous_const)).continuousOn
    exact ((((Real.continuous_exp.comp_continuousOn hc1.neg).mul hc1).mul hc2).mul hc3).neg.aestronglyMeasurable
      measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_neg, abs_mul]
    have h1 := deriv_I_bound hx hα1 hα2
    have hc : |Real.cos (x * t)| ≤ 1 := Real.abs_cos_le_one _
    have hdiv : (1 / 2 : ℝ) * x = x / 2 := by ring
    rw [hdiv]
    nlinarith [abs_nonneg (Real.exp (-(x ^ α)) * x ^ α * Real.log x)]

lemma hasDerivAt_I (t : ℝ) {α : ℝ} (hα : α ∈ Ioo (1 : ℝ) 2) :
    HasDerivAt (fun a => I t a)
      (∫ x in Ioi (0 : ℝ), -(Real.exp (-(x ^ α)) * x ^ α * Real.log x * Real.cos (x * t))) α := by
  have hmem : Ioo (1 : ℝ) 2 ∈ 𝓝 α := isOpen_Ioo.mem_nhds hα
  have hdom : Integrable (fun x : ℝ => 300 * Real.exp (-((1 / 2 : ℝ) * x)))
      (volume.restrict (Ioi (0 : ℝ))) :=
    const_mul_exp_neg_integrableOn (by norm_num) 300
  have hF_meas : ∀ᶠ a in 𝓝 α,
      AEStronglyMeasurable (fun x : ℝ => Real.exp (-(x ^ a)) * Real.cos (x * t))
        (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards [hmem] with a ha
    exact (integrableOn_I_integrand t ha.1.le).aestronglyMeasurable
  have hF_int : Integrable (fun x : ℝ => Real.exp (-(x ^ α)) * Real.cos (x * t))
      (volume.restrict (Ioi (0 : ℝ))) :=
    integrableOn_I_integrand t hα.1.le
  have hF'_meas : AEStronglyMeasurable
      (fun x : ℝ => -(Real.exp (-(x ^ α)) * x ^ α * Real.log x * Real.cos (x * t)))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (integrableOn_deriv_I_integrand t hα.1.le hα.2.le).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), ∀ a ∈ Ioo (1 : ℝ) 2,
      ‖-(Real.exp (-(x ^ a)) * x ^ a * Real.log x * Real.cos (x * t))‖ ≤
        300 * Real.exp (-((1 / 2 : ℝ) * x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx a ha
    rw [Real.norm_eq_abs, abs_neg, abs_mul]
    have h1 := deriv_I_bound hx ha.1.le ha.2.le
    have hc : |Real.cos (x * t)| ≤ 1 := Real.abs_cos_le_one _
    have hdiv : (1 / 2 : ℝ) * x = x / 2 := by ring
    rw [hdiv]
    nlinarith [abs_nonneg (Real.exp (-(x ^ a)) * x ^ a * Real.log x)]
  have hderiv : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), ∀ a ∈ Ioo (1 : ℝ) 2,
      HasDerivAt (fun b => Real.exp (-(x ^ b)) * Real.cos (x * t))
        (-(Real.exp (-(x ^ a)) * x ^ a * Real.log x * Real.cos (x * t))) a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx a _
    have hrpow : HasDerivAt (fun b => x ^ b) (x ^ a * Real.log x) a := by
      have heq : (fun b => x ^ b) = (fun b => Real.exp (Real.log x * b)) := by
        ext b; exact Real.rpow_def_of_pos hx b
      rw [heq]
      have hd : HasDerivAt (fun b : ℝ => Real.exp (Real.log x * b))
          (Real.exp (Real.log x * a) * (Real.log x * 1)) a :=
        ((hasDerivAt_id a).const_mul (Real.log x)).exp
      rw [← Real.rpow_def_of_pos hx a, mul_one] at hd
      exact hd
    have hd2 : HasDerivAt (fun b => Real.exp (-(x ^ b)) * Real.cos (x * t))
        (Real.exp (-(x ^ a)) * -(x ^ a * Real.log x) * Real.cos (x * t)) a :=
      (hrpow.neg.exp).mul_const (Real.cos (x * t))
    have hval : Real.exp (-(x ^ a)) * -(x ^ a * Real.log x) * Real.cos (x * t) =
        -(Real.exp (-(x ^ a)) * x ^ a * Real.log x * Real.cos (x * t)) := by ring
    rwa [hval] at hd2
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hmem hF_meas hF_int hF'_meas
    hbound hdom hderiv).2

lemma continuousOn_I (t : ℝ) : ContinuousOn (fun α => I t α) (Icc (1 : ℝ) 2) := by
  have hdom : Integrable (fun x : ℝ => Real.exp 1 * Real.exp (-(1 * x)))
      (volume.restrict (Ioi (0 : ℝ))) :=
    const_mul_exp_neg_integrableOn (by norm_num) (Real.exp 1)
  refine continuousOn_of_dominated (bound := fun x => Real.exp 1 * Real.exp (-(1 * x))) ?_ ?_ hdom ?_
  · intro a ha
    exact (integrableOn_I_integrand t ha.1).aestronglyMeasurable
  · intro a ha
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), one_mul]
    have hc : |Real.cos (x * t)| ≤ 1 := Real.abs_cos_le_one _
    have he := rpow_exp_bound hx ha.1
    nlinarith [Real.exp_pos (-(x ^ a))]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hcont : Continuous (fun a : ℝ => Real.exp (-(x ^ a)) * Real.cos (x * t)) := by
      rw [show (fun a : ℝ => Real.exp (-(x ^ a)) * Real.cos (x * t)) =
          (fun a : ℝ => Real.exp (-(Real.exp (Real.log x * a))) * Real.cos (x * t)) by
        ext a; rw [Real.rpow_def_of_pos hx a]]
      fun_prop
    exact hcont.continuousOn

lemma hasDerivAt_inv_mul_I (t : ℝ) {α : ℝ} (hα : α ∈ Ioo (1 : ℝ) 2) :
    HasDerivAt (fun a => a⁻¹ * I t a) (-(α ^ 2)⁻¹ * H t α) α := by
  have hα0 : α ≠ 0 := by linarith [hα.1]
  have hd_inv : HasDerivAt (fun a : ℝ => a⁻¹) (-(α ^ 2)⁻¹) α := hasDerivAt_inv hα0
  have hd_I := hasDerivAt_I t hα
  have hprod := hd_inv.mul hd_I
  have hint1 := integrableOn_I_integrand t hα.1.le
  have hint2 := integrableOn_deriv_I_integrand t hα.1.le hα.2.le
  have heq : -(α ^ 2)⁻¹ * I t α +
      α⁻¹ * (∫ x in Ioi (0 : ℝ), -(Real.exp (-(x ^ α)) * x ^ α * Real.log x * Real.cos (x * t))) =
      -(α ^ 2)⁻¹ * H t α := by
    simp only [I, H]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint1.const_mul _) (hint2.const_mul _)]
    congr 1
    ext x
    field_simp
    ring
  rwa [heq] at hprod

lemma I_two_pos (t : ℝ) : 0 < I t 2 := by
  have hK_eq : ∀ s : ℝ, I s 2 = ∫ x in Ioi (0 : ℝ), Real.exp (-(x ^ 2)) * Real.cos (x * s) := by
    intro s
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    rw [Real.rpow_two]
  have hdom1 : ∀ C : ℝ, Integrable (fun x : ℝ => C * Real.exp (-((1 / 2 : ℝ) * x)))
      (volume.restrict (Ioi (0 : ℝ))) :=
    fun C => const_mul_exp_neg_integrableOn (by norm_num) C
  have hgauss_x : ∀ x : ℝ, 0 < x → x * Real.exp (-(x ^ 2)) ≤ 10 * Real.exp (-(x / 2)) := by
    intro x hx
    have hsq0 : 0 ≤ (x - 1 / 2) ^ 2 := sq_nonneg _
    have hsq : -(x ^ 2) ≤ 1 / 4 - x := by linarith
    have h1 : Real.exp (-(x ^ 2)) ≤ Real.exp (1 / 4) * (Real.exp (-(x / 2)) * Real.exp (-(x / 2))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have h2 : x * Real.exp (-(x / 2)) ≤ 2 := by
      have hm := mul_exp_neg_le (c := (1 : ℝ) / 2) (by norm_num) hx.le
      have h1 : (1 : ℝ) / 2 * x = x / 2 := by ring
      have h2' : (1 : ℝ) / ((1 : ℝ) / 2) = 2 := by norm_num
      rwa [h1, h2'] at hm
    have he14 : Real.exp (1 / 4) ≤ 3 := by
      calc Real.exp (1 / 4) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
        _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hstep : x * Real.exp (-(x ^ 2)) ≤
        Real.exp (1 / 4) * (x * Real.exp (-(x / 2))) * Real.exp (-(x / 2)) := by
      nlinarith [Real.exp_pos (-(x / 2)), Real.exp_pos (1 / 4 : ℝ)]
    have hmul : Real.exp (1 / 4) * (x * Real.exp (-(x / 2))) ≤ 10 := by
      nlinarith [Real.exp_pos (1 / 4 : ℝ), Real.exp_pos (-(x / 2))]
    nlinarith [Real.exp_pos (-(x / 2))]
  have hint_cos : ∀ s : ℝ, IntegrableOn (fun x : ℝ => Real.exp (-(x ^ 2)) * Real.cos (x * s)) (Ioi 0) := by
    intro s
    have h2 := integrableOn_I_integrand s (by norm_num : (1 : ℝ) ≤ 2)
    exact h2.congr_fun (fun x _ => by dsimp only; rw [Real.rpow_two]) measurableSet_Ioi
  have hint_sin : ∀ s : ℝ,
      IntegrableOn (fun x : ℝ => -(Real.exp (-(x ^ 2)) * x * Real.sin (x * s))) (Ioi 0) := by
    intro s
    refine (hdom1 10).mono' ?_ ?_
    · exact ((((Real.continuous_exp.comp (continuous_pow 2).neg).mul continuous_id).mul
        (Real.continuous_sin.comp (continuous_id.mul continuous_const))).neg).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hx]
      have hs : |Real.sin (x * s)| ≤ 1 := Real.abs_sin_le_one _
      have hg := hgauss_x x hx
      have hdiv : (1 / 2 : ℝ) * x = x / 2 := by ring
      rw [hdiv]
      have hpos : 0 ≤ Real.exp (-(x ^ 2)) * x := mul_nonneg (Real.exp_pos _).le hx.le
      calc Real.exp (-(x ^ 2)) * x * |Real.sin (x * s)|
          ≤ Real.exp (-(x ^ 2)) * x * 1 := mul_le_mul_of_nonneg_left hs hpos
        _ = x * Real.exp (-(x ^ 2)) := by ring
        _ ≤ 10 * Real.exp (-(x / 2)) := hg
  have hK_deriv : ∀ s : ℝ, HasDerivAt (fun u => I u 2) (-(s / 2) * I s 2) s := by
    intro s
    have hd1 : HasDerivAt (fun u => I u 2)
        (∫ x in Ioi (0 : ℝ), -(Real.exp (-(x ^ 2)) * x * Real.sin (x * s))) s := by
      have h_eq_fn : (fun u => I u 2) =
          (fun u => ∫ x in Ioi (0 : ℝ), Real.exp (-(x ^ 2)) * Real.cos (x * u)) :=
        funext hK_eq
      rw [h_eq_fn]
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun u x => Real.exp (-(x ^ 2)) * Real.cos (x * u))
        (F' := fun u x => -(Real.exp (-(x ^ 2)) * x * Real.sin (x * u)))
        (bound := fun x => 10 * Real.exp (-((1 / 2 : ℝ) * x)))
        (s := univ) univ_mem
        (Eventually.of_forall fun u => (hint_cos u).aestronglyMeasurable)
        (hint_cos s)
        (hint_sin s).aestronglyMeasurable
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx u _
          rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hx]
          have hs : |Real.sin (x * u)| ≤ 1 := Real.abs_sin_le_one _
          have hg := hgauss_x x hx
          have hdiv : (1 / 2 : ℝ) * x = x / 2 := by ring
          rw [hdiv]
          have hpos : 0 ≤ Real.exp (-(x ^ 2)) * x := mul_nonneg (Real.exp_pos _).le hx.le
          calc Real.exp (-(x ^ 2)) * x * |Real.sin (x * u)|
              ≤ Real.exp (-(x ^ 2)) * x * 1 := mul_le_mul_of_nonneg_left hs hpos
            _ = x * Real.exp (-(x ^ 2)) := by ring
            _ ≤ 10 * Real.exp (-(x / 2)) := hg)
        (hdom1 10)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _ u _
          have hd : HasDerivAt (fun v => Real.exp (-(x ^ 2)) * Real.cos (x * v))
              (Real.exp (-(x ^ 2)) * (-Real.sin (x * u) * (x * 1))) u :=
            ((hasDerivAt_id u).const_mul x).cos.const_mul (Real.exp (-(x ^ 2)))
          have hval : Real.exp (-(x ^ 2)) * (-Real.sin (x * u) * (x * 1)) =
              -(Real.exp (-(x ^ 2)) * x * Real.sin (x * u)) := by ring
          rwa [hval] at hd)).2
    -- IBP via FTC on Ioi 0 for f(x) = (1/2) * exp(-(x^2)) * sin(x * s)
    have hftc : ∫ x in Ioi (0 : ℝ),
        (-(Real.exp (-(x ^ 2)) * x * Real.sin (x * s)) +
          (s / 2) * (Real.exp (-(x ^ 2)) * Real.cos (x * s))) = 0 := by
      let f : ℝ → ℝ := fun x => (1 / 2 : ℝ) * Real.exp (-(x ^ 2)) * Real.sin (x * s)
      have hcont : ContinuousWithinAt f (Ici 0) 0 := (by fun_prop : Continuous f).continuousWithinAt
      have hfd : ∀ x ∈ Ioi (0 : ℝ),
          HasDerivAt f (-(Real.exp (-(x ^ 2)) * x * Real.sin (x * s)) +
            (s / 2) * (Real.exp (-(x ^ 2)) * Real.cos (x * s))) x := by
        intro x _
        have h1 : HasDerivAt (fun y => (1 / 2 : ℝ) * Real.exp (-(y ^ 2)))
            ((1 / 2 : ℝ) * (Real.exp (-(x ^ 2)) * -((2 : ℕ) * x ^ (2 - 1)))) x :=
          ((hasDerivAt_pow 2 x).neg.exp).const_mul (1 / 2 : ℝ)
        have h2 : HasDerivAt (fun y => Real.sin (y * s)) (Real.cos (x * s) * (1 * s)) x :=
          ((hasDerivAt_id x).mul_const s).sin
        have hm := h1.mul h2
        have hval : (1 / 2 : ℝ) * (Real.exp (-(x ^ 2)) * -((2 : ℕ) * x ^ (2 - 1))) * Real.sin (x * s) +
            (1 / 2 : ℝ) * Real.exp (-(x ^ 2)) * (Real.cos (x * s) * (1 * s)) =
            -(Real.exp (-(x ^ 2)) * x * Real.sin (x * s)) +
              (s / 2) * (Real.exp (-(x ^ 2)) * Real.cos (x * s)) := by
          norm_num; ring
        rwa [hval] at hm
      have htend : Tendsto f atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_
          (show Tendsto (fun x : ℝ => (1 / 2 : ℝ) * Real.exp (-x)) atTop (𝓝 0) by
            simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul (1 / 2 : ℝ))
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        rw [Real.norm_eq_abs]
        dsimp only [f]
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
          abs_of_pos (Real.exp_pos _)]
        have hs : |Real.sin (x * s)| ≤ 1 := Real.abs_sin_le_one _
        have hsq : x ≤ x ^ 2 := by nlinarith
        have he : Real.exp (-(x ^ 2)) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
        have hpos : 0 ≤ (1 / 2 : ℝ) * Real.exp (-(x ^ 2)) := by positivity
        calc (1 / 2 : ℝ) * Real.exp (-(x ^ 2)) * |Real.sin (x * s)|
            ≤ (1 / 2 : ℝ) * Real.exp (-(x ^ 2)) * 1 := mul_le_mul_of_nonneg_left hs hpos
          _ ≤ (1 / 2 : ℝ) * Real.exp (-x) := by linarith
      have hres := integral_Ioi_of_hasDerivAt_of_tendsto hcont hfd
        ((hint_sin s).add ((hint_cos s).const_mul (s / 2))) htend
      simp only [f, zero_mul, Real.sin_zero, mul_zero, sub_zero] at hres
      exact hres
    rw [integral_add (hint_sin s) ((hint_cos s).const_mul (s / 2)), integral_const_mul, ← hK_eq s] at hftc
    have heq : (∫ x in Ioi (0 : ℝ), -(Real.exp (-(x ^ 2)) * x * Real.sin (x * s))) =
        -(s / 2) * I s 2 := by linarith
    rwa [heq] at hd1
  let G : ℝ → ℝ := fun s => Real.exp (s ^ 2 / 4) * I s 2
  have hG_deriv : ∀ s : ℝ, HasDerivAt G 0 s := by
    intro s
    have h1 : HasDerivAt (fun u => Real.exp (u ^ 2 / 4))
        (Real.exp (s ^ 2 / 4) * ((2 : ℕ) * s ^ (2 - 1) / 4)) s :=
      ((hasDerivAt_pow 2 s).div_const 4).exp
    have hm := h1.mul (hK_deriv s)
    have hval : Real.exp (s ^ 2 / 4) * ((2 : ℕ) * s ^ (2 - 1) / 4) * I s 2 +
        Real.exp (s ^ 2 / 4) * (-(s / 2) * I s 2) = 0 := by norm_num; ring
    rwa [hval] at hm
  have hG_const : G t = G 0 :=
    is_const_of_deriv_eq_zero (fun s => (hG_deriv s).differentiableAt) (fun s => (hG_deriv s).deriv) t 0
  have hI0_pos : 0 < I 0 2 := by
    rw [hK_eq 0]
    simp only [mul_zero, Real.cos_zero, mul_one]
    have hsub : Ioc (0 : ℝ) 1 ⊆ Ioi (0 : ℝ) := fun x hx => hx.1
    have hint : IntegrableOn (fun x : ℝ => Real.exp (-(x ^ 2))) (Ioi 0) :=
      (hint_cos 0).congr_fun (fun x _ => by simp) measurableSet_Ioi
    have hle1 : ∫ x in Ioc (0 : ℝ) 1, Real.exp (-1) ≤ ∫ x in Ioc (0 : ℝ) 1, Real.exp (-(x ^ 2)) := by
      refine setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub)
        measurableSet_Ioc (fun x hx => Real.exp_le_exp.mpr (by nlinarith [hx.1, hx.2]))
    have hle2 : ∫ x in Ioc (0 : ℝ) 1, Real.exp (-(x ^ 2)) ≤ ∫ x in Ioi (0 : ℝ), Real.exp (-(x ^ 2)) :=
      setIntegral_mono_set hint (Eventually.of_forall fun x => (Real.exp_pos _).le)
        (Eventually.of_forall hsub)
    have hval : ∫ x in Ioc (0 : ℝ) 1, Real.exp (-1) = Real.exp (-1) := by simp
    linarith [Real.exp_pos (-1)]
  dsimp only [G] at hG_const
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Real.exp_zero,
    one_mul] at hG_const
  have hexp_pos : 0 < Real.exp (t ^ 2 / 4) := Real.exp_pos _
  nlinarith

lemma main_of_H_nonneg (hH : ∀ t : ℝ, 0 ≤ t → ∀ α ∈ Ioo (1 : ℝ) 2, 0 ≤ H t α) :
    ∀ δ : ℝ, 1 < δ → ∀ t : ℝ, AntitoneOn (fun α : ℝ => OMA.S_mo_363667.ft δ t α) (Ioo 1 2) := by
  intro δ hδ t
  wlog ht : 0 ≤ t generalizing t
  · push Not at ht
    have hneg := this (-t) (by linarith)
    have heq : (fun α : ℝ => OMA.S_mo_363667.ft δ t α) =
        (fun α : ℝ => OMA.S_mo_363667.ft δ (-t) α) := by
      ext α
      simp only [OMA.S_mo_363667.ft, mul_neg, Real.cos_neg]
    rwa [heq]
  have hAnti_inv : AntitoneOn (fun α : ℝ => α⁻¹ * I t α) (Icc 1 2) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 1 2) ?_ ?_ ?_
    · exact (continuousOn_inv₀.mono (fun x hx => ne_of_gt (by linarith [hx.1]))).mul (continuousOn_I t)
    · rw [interior_Icc]
      exact fun α hα => (hasDerivAt_inv_mul_I t hα).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro α hα
      rw [(hasDerivAt_inv_mul_I t hα).deriv]
      have hpos : 0 ≤ (α ^ 2)⁻¹ := by positivity
      have hh := hH t ht α hα
      nlinarith
  have hpos_inv : ∀ α ∈ Ioo (1 : ℝ) 2, 0 < α⁻¹ * I t α := by
    intro α hα
    have hle := hAnti_inv ⟨hα.1.le, hα.2.le⟩ ⟨by norm_num, le_refl 2⟩ hα.2.le
    have h2pos : 0 < (2 : ℝ)⁻¹ * I t 2 := mul_pos (by norm_num) (I_two_pos t)
    linarith
  intro α₁ hα₁ α₂ hα₂ hle
  have hft_eq : ∀ α ∈ Ioo (1 : ℝ) 2,
      OMA.S_mo_363667.ft δ t α = α ^ (-(δ - 1)) * (α⁻¹ * I t α) := by
    intro α hα
    have hα0 : 0 < α := by linarith [hα.1]
    simp only [OMA.S_mo_363667.ft, I]
    rw [← mul_assoc, ← Real.rpow_neg_one α, ← Real.rpow_add hα0]
    congr 2; ring
  dsimp only
  rw [hft_eq α₁ hα₁, hft_eq α₂ hα₂]
  have hpow_anti : α₂ ^ (-(δ - 1)) ≤ α₁ ^ (-(δ - 1)) := by
    have hpos1 : 0 < α₁ := by linarith [hα₁.1]
    have hpos2 : 0 < α₂ := by linarith [hα₂.1]
    rw [Real.rpow_neg hpos1.le, Real.rpow_neg hpos2.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hpos1 _)
      (Real.rpow_le_rpow hpos1.le hle (by linarith))
  have hinv_anti : α₂⁻¹ * I t α₂ ≤ α₁⁻¹ * I t α₁ :=
    hAnti_inv ⟨hα₁.1.le, hα₁.2.le⟩ ⟨hα₂.1.le, hα₂.2.le⟩ hle
  have h3 : 0 ≤ α₂⁻¹ * I t α₂ := (hpos_inv α₂ hα₂).le
  exact mul_le_mul hpow_anti hinv_anti h3 (Real.rpow_nonneg (by linarith [hα₁.1]) _)

/-! ### Section 2: Elementary Straight-Ray Contour Rotation via Holomorphic Cauchy–Riemann -/

/-- General straight-ray contour rotation for `f(r, θ) = Ψ(log r + i θ) * exp(i θ)` where `Ψ : ℂ → ℂ`
    is holomorphic everywhere (`HasDerivAt Ψ (Ψ' z) z`). -/
lemma ray_rotation_re_of_holomorphic {a b : ℝ} (hab : a ≤ b)
    {Ψ Ψ' : ℂ → ℂ} {bound : ℝ → ℝ}
    (hΨ : ∀ z : ℂ, HasDerivAt Ψ (Ψ' z) z)
    (hΨ'_cont : Continuous Ψ')
    (hbound_int : IntegrableOn bound (Ioi (0 : ℝ)))
    (hΨ_le : ∀ θ ∈ Icc a b, ∀ r ∈ Ioi (0 : ℝ),
      ‖Ψ ((Real.log r : ℂ) + Complex.I * θ)‖ ≤ bound r)
    (hΨ'_le : ∀ θ ∈ Ioo a b, ∀ r ∈ Ioi (0 : ℝ),
      ‖Ψ' ((Real.log r : ℂ) + Complex.I * θ)‖ ≤ bound r)
    (htend0 : ∀ θ ∈ Ioo a b,
      Tendsto (fun r : ℝ => (r : ℂ) * Ψ ((Real.log r : ℂ) + Complex.I * θ)) (𝓝[>] 0) (𝓝 0))
    (htendInf : ∀ θ ∈ Ioo a b,
      Tendsto (fun r : ℝ => (r : ℂ) * Ψ ((Real.log r : ℂ) + Complex.I * θ)) atTop (𝓝 0)) :
    (∫ r in Ioi (0 : ℝ), Ψ ((Real.log r : ℂ) + Complex.I * a) * Complex.exp (Complex.I * a)).re =
    (∫ r in Ioi (0 : ℝ), Ψ ((Real.log r : ℂ) + Complex.I * b) * Complex.exp (Complex.I * b)).re := by
  let L : ℝ → ℝ → ℂ := fun r θ => (Real.log r : ℂ) + Complex.I * θ
  let f : ℝ → ℝ → ℂ := fun r θ => Ψ (L r θ) * Complex.exp (Complex.I * θ)
  let fθ : ℝ → ℝ → ℂ := fun r θ => Complex.I * (Ψ' (L r θ) + Ψ (L r θ)) * Complex.exp (Complex.I * θ)
  have hΨ_cont : Continuous Ψ := continuous_iff_continuousAt.mpr fun z => (hΨ z).continuousAt
  have hexp_norm : ∀ θ : ℝ, ‖Complex.exp (Complex.I * θ)‖ = 1 := fun θ => by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
  have hf_norm : ∀ θ ∈ Icc a b, ∀ r ∈ Ioi (0 : ℝ), ‖f r θ‖ ≤ bound r := by
    intro θ hθ r hr
    dsimp only [f, L]
    rw [norm_mul, hexp_norm, mul_one]
    exact hΨ_le θ hθ r hr
  have hfθ_norm : ∀ θ ∈ Ioo a b, ∀ r ∈ Ioi (0 : ℝ), ‖fθ r θ‖ ≤ 2 * bound r := by
    intro θ hθ r hr
    dsimp only [fθ, L]
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, hexp_norm, mul_one]
    have h1 := hΨ'_le θ hθ r hr
    have h2 := hΨ_le θ ⟨hθ.1.le, hθ.2.le⟩ r hr
    linarith [norm_add_le (Ψ' ((Real.log r : ℂ) + Complex.I * θ)) (Ψ ((Real.log r : ℂ) + Complex.I * θ))]
  have hL_cont_r : ∀ θ : ℝ, ContinuousOn (fun r : ℝ => L r θ) (Ioi 0) := fun θ =>
    (Complex.continuous_ofReal.continuousOn.comp (continuousOn_id.log (fun x hx => ne_of_gt hx))
      (mapsTo_univ _ _)).add continuousOn_const
  have hf_meas : ∀ θ : ℝ, AEStronglyMeasurable (fun r => f r θ) (volume.restrict (Ioi 0)) := fun θ =>
    ((hΨ_cont.continuousOn.comp (hL_cont_r θ) (mapsTo_univ _ _)).mul
      continuousOn_const).aestronglyMeasurable measurableSet_Ioi
  have hfθ_meas : ∀ θ : ℝ, AEStronglyMeasurable (fun r => fθ r θ) (volume.restrict (Ioi 0)) := fun θ =>
    ((continuousOn_const.mul ((hΨ'_cont.continuousOn.comp (hL_cont_r θ) (mapsTo_univ _ _)).add
      (hΨ_cont.continuousOn.comp (hL_cont_r θ) (mapsTo_univ _ _)))).mul
      continuousOn_const).aestronglyMeasurable measurableSet_Ioi
  let Jc : ℝ → ℂ := fun θ => ∫ r in Ioi (0 : ℝ), f r θ
  let J : ℝ → ℝ := fun θ => (Jc θ).re
  have hJc_cont : ContinuousOn Jc (Icc a b) := by
    refine continuousOn_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
    · intro θ _; exact hf_meas θ
    · intro θ hθ
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact hf_norm θ hθ r hr
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
      have hLθ : Continuous (fun θ : ℝ => L r θ) := by dsimp only [L]; fun_prop
      exact ((hΨ_cont.comp hLθ).mul (by fun_prop)).continuousOn
  have hJ_cont : ContinuousOn J (Icc a b) := Complex.continuous_re.comp_continuousOn hJc_cont
  have hJc_deriv : ∀ θ ∈ Ioo a b, HasDerivAt Jc 0 θ := by
    intro θ hθ
    have hmem : Ioo a b ∈ 𝓝 θ := isOpen_Ioo.mem_nhds hθ
    have hF_int : Integrable (fun r => f r θ) (volume.restrict (Ioi 0)) := by
      refine hbound_int.mono' (hf_meas θ) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact hf_norm θ ⟨hθ.1.le, hθ.2.le⟩ r hr
    have hbound2 : Integrable (fun r => 2 * bound r) (volume.restrict (Ioi 0)) :=
      hbound_int.const_mul 2
    have hderiv_pt : ∀ r ∈ Ioi (0 : ℝ), ∀ u ∈ Ioo a b, HasDerivAt (fun v => f r v) (fθ r u) u := by
      intro r _ u _
      have hI_mul : HasDerivAt (fun v : ℝ => Complex.I * (v : ℂ)) Complex.I u := by
        have h1 : HasDerivAt (fun v : ℝ => Complex.I * (v : ℂ)) (Complex.I * 1) u :=
          Complex.ofRealCLM.hasDerivAt.const_mul Complex.I
        rwa [mul_one] at h1
      have hL_d : HasDerivAt (fun v : ℝ => L r v) Complex.I u := hI_mul.const_add (Real.log r : ℂ)
      have hΨ_d : HasDerivAt (fun v : ℝ => Ψ (L r v)) (Complex.I * Ψ' (L r u)) u := by
        have h := ((hΨ (L r u)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u hL_d
        simpa [Function.comp_def, mul_comm] using h
      have hexp_d : HasDerivAt (fun v : ℝ => Complex.exp (Complex.I * v))
          (Complex.I * Complex.exp (Complex.I * u)) u := by
        have h := ((Complex.hasDerivAt_exp (Complex.I * u)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u hI_mul
        simpa [Function.comp_def, mul_comm] using h
      have hm := hΨ_d.mul hexp_d
      have hval : Complex.I * Ψ' (L r u) * Complex.exp (Complex.I * u) +
          Ψ (L r u) * (Complex.I * Complex.exp (Complex.I * u)) = fθ r u := by
        dsimp only [fθ]; ring
      rwa [hval] at hm
    have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioo a b) hmem
      (Eventually.of_forall hf_meas) hF_int (hfθ_meas θ)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr u hu
        exact hfθ_norm u hu r hr)
      hbound2
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr u hu
        exact hderiv_pt r hr u hu)).2
    have hint_zero : ∫ r in Ioi (0 : ℝ), fθ r θ = 0 := by
      let G : ℝ → ℂ := fun r => if r = 0 then 0 else (r : ℂ) * f r θ
      have hG0 : ContinuousWithinAt G (Ici 0) 0 := by
        rw [ContinuousWithinAt, show G 0 = 0 by simp [G]]
        have ht := (htend0 θ hθ).mul_const (Complex.exp (Complex.I * θ))
        rw [zero_mul] at ht
        rw [Metric.tendsto_nhdsWithin_nhds] at ht ⊢
        intro ε hε
        rcases ht ε hε with ⟨δ, hδ, hmem_δ⟩
        refine ⟨δ, hδ, fun r hr hdist => ?_⟩
        by_cases hr0 : r = 0
        · simp [G, hr0, hε]
        · have hrpos : r ∈ Ioi (0 : ℝ) := lt_of_le_of_ne hr (Ne.symm hr0)
          have hval : G r = (r : ℂ) * Ψ (L r θ) * Complex.exp (Complex.I * θ) := by
            simp [G, hr0, f, mul_assoc]
          rw [hval]
          exact hmem_δ hrpos hdist
      have hG_deriv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt G (-Complex.I * fθ r θ) r := by
        intro r hr
        have hEq : G =ᶠ[𝓝 r] fun u : ℝ => (u : ℂ) * f u θ := by
          filter_upwards [isOpen_Ioi.mem_nhds hr] with u hu
          have hu0 : u ≠ 0 := ne_of_gt hu
          simp [G, hu0]
        refine HasDerivAt.congr_of_eventuallyEq ?_ hEq
        have hL_dr : HasDerivAt (fun u : ℝ => L u θ) ((r : ℂ)⁻¹) r := by
          have hlog : HasDerivAt Real.log r⁻¹ r := Real.hasDerivAt_log (ne_of_gt hr)
          have hcomp : HasDerivAt (fun u : ℝ => (Real.log u : ℂ)) ((r⁻¹ : ℝ) : ℂ) r := by
            have := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r hlog
            simpa [Function.comp_def] using this
          simpa [L] using hcomp.add_const (Complex.I * θ)
        have hΨ_dr : HasDerivAt (fun u : ℝ => Ψ (L u θ)) ((r : ℂ)⁻¹ * Ψ' (L r θ)) r := by
          have h := ((hΨ (L r θ)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt r hL_dr
          simpa [Function.comp_def, mul_comm] using h
        have hrf : HasDerivAt (fun u : ℝ => (u : ℂ) * Ψ (L u θ))
            (1 * Ψ (L r θ) + (r : ℂ) * ((r : ℂ)⁻¹ * Ψ' (L r θ))) r :=
          Complex.ofRealCLM.hasDerivAt.mul hΨ_dr
        have hrf2 : HasDerivAt (fun u : ℝ => (u : ℂ) * f u θ)
            ((1 * Ψ (L r θ) + (r : ℂ) * ((r : ℂ)⁻¹ * Ψ' (L r θ))) * Complex.exp (Complex.I * θ)) r := by
          have := hrf.mul_const (Complex.exp (Complex.I * θ))
          simpa [f, mul_assoc] using this
        have hval : (1 * Ψ (L r θ) + (r : ℂ) * ((r : ℂ)⁻¹ * Ψ' (L r θ))) * Complex.exp (Complex.I * θ) =
            -Complex.I * fθ r θ := by
          have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
          dsimp only [fθ]
          field_simp
          ring_nf
          simp [Complex.I_sq]
        rwa [hval] at hrf2
      have hG_int : IntegrableOn (fun r => -Complex.I * fθ r θ) (Ioi 0) := by
        refine (hbound_int.const_mul 2).mono' ((hfθ_meas θ).const_mul _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
        exact hfθ_norm θ hθ r hr
      have hG_inf : Tendsto G atTop (𝓝 0) := by
        have ht := (htendInf θ hθ).mul_const (Complex.exp (Complex.I * θ))
        rw [zero_mul] at ht
        refine ht.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
        have hr0 : r ≠ 0 := ne_of_gt hr
        simp [G, hr0, f, L, mul_assoc]
      have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hG0 hG_deriv hG_int hG_inf
      simp only [G, ↓reduceIte, sub_zero] at hftc
      rw [integral_const_mul] at hftc
      have hmul := congrArg (fun z => Complex.I * z) hftc
      simpa [← mul_assoc] using hmul
    rwa [hint_zero] at hd_int
  have hJ_deriv : ∀ θ ∈ Ioo a b, HasDerivAt J 0 θ := by
    intro θ hθ
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ (hJc_deriv θ hθ)
    simpa [J, Function.comp_def] using h
  have hAnti : AntitoneOn J (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hJ_cont ?_ ?_
    · rw [interior_Icc]; exact fun θ hθ => (hJ_deriv θ hθ).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro θ hθ; rw [(hJ_deriv θ hθ).deriv]
  have hMono : MonotoneOn J (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hJ_cont ?_ ?_
    · rw [interior_Icc]; exact fun θ hθ => (hJ_deriv θ hθ).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro θ hθ; rw [(hJ_deriv θ hθ).deriv]
  exact le_antisymm (hMono ⟨le_refl a, hab⟩ ⟨hab, le_refl b⟩ hab)
    (hAnti ⟨le_refl a, hab⟩ ⟨hab, le_refl b⟩ hab)

/-- The holomorphic function `Ψ_ray` giving `H(t, α)` along any ray `z = r e^{iθ}`. -/
noncomputable def ΨRay (t α : ℝ) (L : ℂ) : ℂ :=
  (1 + (α : ℂ) * Complex.exp ((α : ℂ) * L) * L) *
    Complex.exp (-Complex.exp ((α : ℂ) * L) + Complex.I * (t : ℂ) * Complex.exp L)

/-- The derivative `ΨRay'` of `ΨRay` with respect to `L : ℂ`. -/
noncomputable def ΨRay' (t α : ℝ) (L : ℂ) : ℂ :=
  ((α : ℂ) * Complex.exp ((α : ℂ) * L) * ((α : ℂ) * L + 1) +
    (1 + (α : ℂ) * Complex.exp ((α : ℂ) * L) * L) *
      (-(α : ℂ) * Complex.exp ((α : ℂ) * L) + Complex.I * (t : ℂ) * Complex.exp L)) *
    Complex.exp (-Complex.exp ((α : ℂ) * L) + Complex.I * (t : ℂ) * Complex.exp L)

lemma hasDerivAt_ΨRay (t α : ℝ) (L : ℂ) : HasDerivAt (ΨRay t α) (ΨRay' t α L) L := by
  have hW : HasDerivAt (fun z : ℂ => Complex.exp ((α : ℂ) * z))
      (Complex.exp ((α : ℂ) * L) * (α : ℂ)) L := by
    have h1 : HasDerivAt (fun z : ℂ => (α : ℂ) * z) (α : ℂ) L := by
      simpa using (hasDerivAt_id L).const_mul (α : ℂ)
    exact (Complex.hasDerivAt_exp _).comp L h1
  have hZ : HasDerivAt (fun z : ℂ => Complex.I * (t : ℂ) * Complex.exp z)
      (Complex.I * (t : ℂ) * Complex.exp L) L :=
    (Complex.hasDerivAt_exp L).const_mul _
  have hP : HasDerivAt (fun z : ℂ => 1 + (α : ℂ) * Complex.exp ((α : ℂ) * z) * z)
      ((α : ℂ) * (Complex.exp ((α : ℂ) * L) * (α : ℂ)) * L +
        (α : ℂ) * Complex.exp ((α : ℂ) * L) * 1) L :=
    ((hW.const_mul (α : ℂ)).mul (hasDerivAt_id L)).const_add 1
  have hE : HasDerivAt (fun z : ℂ => Complex.exp (-Complex.exp ((α : ℂ) * z) +
        Complex.I * (t : ℂ) * Complex.exp z))
      (Complex.exp (-Complex.exp ((α : ℂ) * L) + Complex.I * (t : ℂ) * Complex.exp L) *
        (-(Complex.exp ((α : ℂ) * L) * (α : ℂ)) + Complex.I * (t : ℂ) * Complex.exp L)) L :=
    (Complex.hasDerivAt_exp _).comp L (hW.neg.add hZ)
  have hm := hP.mul hE
  have hval : ((α : ℂ) * (Complex.exp ((α : ℂ) * L) * (α : ℂ)) * L +
      (α : ℂ) * Complex.exp ((α : ℂ) * L) * 1) *
      Complex.exp (-Complex.exp ((α : ℂ) * L) + Complex.I * (t : ℂ) * Complex.exp L) +
      (1 + (α : ℂ) * Complex.exp ((α : ℂ) * L) * L) *
      (Complex.exp (-Complex.exp ((α : ℂ) * L) + Complex.I * (t : ℂ) * Complex.exp L) *
        (-(Complex.exp ((α : ℂ) * L) * (α : ℂ)) + Complex.I * (t : ℂ) * Complex.exp L)) =
      ΨRay' t α L := by
    dsimp only [ΨRay']; ring
  rwa [hval] at hm

/-- Linearized holomorphic function `ΨLin` for the asymptotic tail `t ≥ 10`. -/
noncomputable def ΨLin (t α : ℝ) (L : ℂ) : ℂ :=
  (1 + Complex.exp ((α : ℂ) * L) * ((α : ℂ) * L - 1)) *
    Complex.exp (Complex.I * (t : ℂ) * Complex.exp L)

noncomputable def ΨLin' (t α : ℝ) (L : ℂ) : ℂ :=
  ((α : ℂ) * Complex.exp ((α : ℂ) * L) * ((α : ℂ) * L) +
    (1 + Complex.exp ((α : ℂ) * L) * ((α : ℂ) * L - 1)) *
      (Complex.I * (t : ℂ) * Complex.exp L)) *
    Complex.exp (Complex.I * (t : ℂ) * Complex.exp L)

lemma hasDerivAt_ΨLin (t α : ℝ) (L : ℂ) : HasDerivAt (ΨLin t α) (ΨLin' t α L) L := by
  have hW : HasDerivAt (fun z : ℂ => Complex.exp ((α : ℂ) * z))
      (Complex.exp ((α : ℂ) * L) * (α : ℂ)) L := by
    have h1 : HasDerivAt (fun z : ℂ => (α : ℂ) * z) (α : ℂ) L := by
      simpa using (hasDerivAt_id L).const_mul (α : ℂ)
    exact (Complex.hasDerivAt_exp _).comp L h1
  have hZ : HasDerivAt (fun z : ℂ => Complex.I * (t : ℂ) * Complex.exp z)
      (Complex.I * (t : ℂ) * Complex.exp L) L :=
    (Complex.hasDerivAt_exp L).const_mul _
  have hLsub : HasDerivAt (fun z : ℂ => (α : ℂ) * z - 1) ((α : ℂ) * 1) L :=
    ((hasDerivAt_id L).const_mul (α : ℂ)).sub_const 1
  have hP : HasDerivAt (fun z : ℂ => 1 + Complex.exp ((α : ℂ) * z) * ((α : ℂ) * z - 1))
      (Complex.exp ((α : ℂ) * L) * (α : ℂ) * ((α : ℂ) * L - 1) +
        Complex.exp ((α : ℂ) * L) * ((α : ℂ) * 1)) L :=
    (hW.mul hLsub).const_add 1
  have hE : HasDerivAt (fun z : ℂ => Complex.exp (Complex.I * (t : ℂ) * Complex.exp z))
      (Complex.exp (Complex.I * (t : ℂ) * Complex.exp L) *
        (Complex.I * (t : ℂ) * Complex.exp L)) L :=
    (Complex.hasDerivAt_exp _).comp L hZ
  have hm := hP.mul hE
  have hval : (Complex.exp ((α : ℂ) * L) * (α : ℂ) * ((α : ℂ) * L - 1) +
      Complex.exp ((α : ℂ) * L) * ((α : ℂ) * 1)) *
      Complex.exp (Complex.I * (t : ℂ) * Complex.exp L) +
      (1 + Complex.exp ((α : ℂ) * L) * ((α : ℂ) * L - 1)) *
      (Complex.exp (Complex.I * (t : ℂ) * Complex.exp L) *
        (Complex.I * (t : ℂ) * Complex.exp L)) = ΨLin' t α L := by
    dsimp only [ΨLin']; ring
  rwa [hval] at hm

/-- Helper identities for `exp(L)` and `exp(α * L)` when `L = log r + I * θ` (`r > 0`). -/
lemma cexp_L_eq {r θ : ℝ} (hr : 0 < r) :
    Complex.exp ((Real.log r : ℂ) + Complex.I * θ) = (r : ℂ) * Complex.exp (Complex.I * θ) := by
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr]

lemma cexp_mul_L_eq {α r θ : ℝ} (hr : 0 < r) :
    Complex.exp ((α : ℂ) * ((Real.log r : ℂ) + Complex.I * θ)) =
      ((r ^ α : ℝ) : ℂ) * Complex.exp (Complex.I * (α * θ : ℝ)) := by
  rw [mul_add, Complex.exp_add, ← Complex.ofReal_mul, ← Complex.ofReal_exp, mul_comm α (Real.log r),
    ← Real.rpow_def_of_pos hr α]
  congr 1; push_cast; ring

lemma norm_cexp_L {r θ : ℝ} (hr : 0 < r) :
    ‖Complex.exp ((Real.log r : ℂ) + Complex.I * θ)‖ = r := by
  rw [cexp_L_eq hr, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma norm_cexp_mul_L {α r θ : ℝ} (hr : 0 < r) :
    ‖Complex.exp ((α : ℂ) * ((Real.log r : ℂ) + Complex.I * θ))‖ = r ^ α := by
  rw [cexp_mul_L_eq hr, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hr α), mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, mul_one]

lemma re_cexp_mul_L {α r θ : ℝ} (hr : 0 < r) :
    (Complex.exp ((α : ℂ) * ((Real.log r : ℂ) + Complex.I * θ))).re = r ^ α * Real.cos (α * θ) := by
  rw [cexp_mul_L_eq hr, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

lemma re_I_mul_t_mul_cexp_L {t r θ : ℝ} (hr : 0 < r) :
    (Complex.I * (t : ℂ) * Complex.exp ((Real.log r : ℂ) + Complex.I * θ)).re =
      -(t * r * Real.sin θ) := by
  rw [cexp_L_eq hr, mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Polynomial-log dominance against `exp(-c r)`: if `0 < c`, `r > 0`, `α ∈ [1, 2]`, `|θ| ≤ π`,
    then all polynomial/log factors times `exp(-2 c r)` are bounded by `C * exp(-c r)`. -/
lemma poly_log_exp_bound {c r α θ t : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hα1 : 1 ≤ α) (hα2 : α ≤ 2) (hθ : |θ| ≤ Real.pi) (ht : 0 ≤ t) :
    let L : ℂ := (Real.log r : ℂ) + Complex.I * θ
    let W := Complex.exp ((α : ℂ) * L)
    let Z := Complex.I * (t : ℂ) * Complex.exp L
    (‖1 + (α : ℂ) * W * L‖ + ‖(α : ℂ) * W * ((α : ℂ) * L + 1) +
        (1 + (α : ℂ) * W * L) * (-(α : ℂ) * W + Z)‖ +
      ‖1 + W * ((α : ℂ) * L - 1)‖ + ‖(α : ℂ) * W * ((α : ℂ) * L) +
        (1 + W * ((α : ℂ) * L - 1)) * Z‖) * Real.exp (-(2 * c * r)) ≤
    (300 * (1 + t) * (1 + (6 / c) ^ 6)) * Real.exp (-(c * r)) := by
  intro L W Z
  have hW : ‖W‖ = r ^ α := norm_cexp_mul_L hr
  have hZ : ‖Z‖ = t * r := by
    dsimp only [Z]
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht, norm_cexp_L hr]
  have hL : ‖L‖ ≤ |Real.log r| + 4 := by
    dsimp only [L]
    have h1 := norm_add_le (Real.log r : ℂ) (Complex.I * (θ : ℂ))
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs] at h1
    linarith [Real.pi_lt_four]
  have hWL : ‖W‖ * ‖L‖ ≤ 5 * (1 + r ^ (3 : ℕ)) := by
    rw [hW]
    by_cases hr1 : r ≤ 1
    · have h1 := abs_rpow_mul_log_le_one hr hr1 hα1
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr α)] at h1
      have h2 : r ^ α ≤ 1 := Real.rpow_le_one hr.le hr1 (by linarith)
      have h3 : 0 ≤ r ^ (3 : ℕ) := by positivity
      nlinarith [Real.rpow_pos_of_pos hr α]
    · push Not at hr1
      have hlog : |Real.log r| = Real.log r := abs_of_nonneg (Real.log_nonneg hr1.le)
      have hlogr : Real.log r ≤ r := by linarith [Real.log_le_sub_one_of_pos hr]
      have hra : r ^ α ≤ r ^ (2 : ℕ) := by
        calc r ^ α ≤ r ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1.le hα2
          _ = r ^ (2 : ℕ) := Real.rpow_two r
      have hrr : r ^ (2 : ℕ) * r = r ^ (3 : ℕ) := by ring
      have hr23 : r ^ (2 : ℕ) ≤ r ^ (3 : ℕ) := by nlinarith
      nlinarith [Real.rpow_pos_of_pos hr α]
  have hW_le : ‖W‖ ≤ 1 + r ^ (2 : ℕ) := by
    rw [hW]
    by_cases hr1 : r ≤ 1
    · have : r ^ α ≤ 1 := Real.rpow_le_one hr.le hr1 (by linarith)
      nlinarith [sq_nonneg r]
    · push Not at hr1
      have : r ^ α ≤ r ^ (2 : ℕ) := by
        calc r ^ α ≤ r ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1.le hα2
          _ = r ^ (2 : ℕ) := Real.rpow_two r
      linarith
  set R : ℝ := 1 + r ^ (3 : ℕ)
  have hr3_nonneg : 0 ≤ r ^ (3 : ℕ) := by positivity
  have hR1 : 1 ≤ R := by dsimp only [R]; linarith
  have hR_pos : 0 < R := by linarith
  have hr_le : r ≤ R := by
    dsimp only [R]
    by_cases hr1 : r ≤ 1
    · linarith
    · push Not at hr1
      have : r ≤ r ^ (3 : ℕ) := by nlinarith
      linarith
  have hW_R : ‖W‖ ≤ 2 * R := by
    have : r ^ (2 : ℕ) ≤ 1 + r ^ (3 : ℕ) := by
      by_cases hr1 : r ≤ 1
      · nlinarith
      · push Not at hr1; nlinarith
    linarith
  have hαn : ‖(α : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  have hαWL : ‖(α : ℂ)‖ * (‖W‖ * ‖L‖) ≤ 10 * R := by
    have := mul_le_mul hαn hWL (by positivity) (by norm_num)
    linarith
  have hα2WL : ‖(α : ℂ)‖ * ‖(α : ℂ)‖ * (‖W‖ * ‖L‖) ≤ 20 * R := by
    have h4 : ‖(α : ℂ)‖ * ‖(α : ℂ)‖ ≤ 4 := by nlinarith [norm_nonneg (α : ℂ)]
    have := mul_le_mul h4 hWL (by positivity) (by norm_num)
    linarith
  have hαW : ‖(α : ℂ)‖ * ‖W‖ ≤ 4 * R := by
    have := mul_le_mul hαn hW_R (norm_nonneg W) (by norm_num)
    linarith
  have hT1 : ‖1 + (α : ℂ) * W * L‖ ≤ 11 * R := by
    calc ‖1 + (α : ℂ) * W * L‖
        ≤ ‖(1 : ℂ)‖ + ‖(α : ℂ) * W * L‖ := norm_add_le _ _
      _ = 1 + ‖(α : ℂ)‖ * (‖W‖ * ‖L‖) := by rw [norm_one, norm_mul, norm_mul]; ring
      _ ≤ 1 + 10 * R := by linarith
      _ ≤ 11 * R := by linarith
  have hT2a : ‖(α : ℂ) * W * ((α : ℂ) * L + 1)‖ ≤ 24 * R := by
    have h1 : (α : ℂ) * W * ((α : ℂ) * L + 1) = (α : ℂ) * (α : ℂ) * (W * L) + (α : ℂ) * W := by ring
    rw [h1]
    calc ‖(α : ℂ) * (α : ℂ) * (W * L) + (α : ℂ) * W‖
        ≤ ‖(α : ℂ) * (α : ℂ) * (W * L)‖ + ‖(α : ℂ) * W‖ := norm_add_le _ _
      _ = ‖(α : ℂ)‖ * ‖(α : ℂ)‖ * (‖W‖ * ‖L‖) + ‖(α : ℂ)‖ * ‖W‖ := by
          rw [norm_mul, norm_mul, norm_mul, norm_mul]
      _ ≤ 20 * R + 4 * R := by linarith
      _ = 24 * R := by ring
  have hT2b : ‖-(α : ℂ) * W + Z‖ ≤ (4 + t) * R := by
    calc ‖-(α : ℂ) * W + Z‖
        ≤ ‖-(α : ℂ) * W‖ + ‖Z‖ := norm_add_le _ _
      _ = ‖(α : ℂ)‖ * ‖W‖ + t * r := by rw [norm_mul, norm_neg, hZ]
      _ ≤ 4 * R + t * R := by nlinarith
      _ = (4 + t) * R := by ring
  have hT2 : ‖(α : ℂ) * W * ((α : ℂ) * L + 1) + (1 + (α : ℂ) * W * L) * (-(α : ℂ) * W + Z)‖ ≤
      (68 + 11 * t) * R ^ 2 := by
    have hprod : ‖1 + (α : ℂ) * W * L‖ * ‖-(α : ℂ) * W + Z‖ ≤ (11 * R) * ((4 + t) * R) :=
      mul_le_mul hT1 hT2b (norm_nonneg _) (by positivity)
    have hRleR2 : R ≤ R ^ 2 := by nlinarith
    calc ‖(α : ℂ) * W * ((α : ℂ) * L + 1) + (1 + (α : ℂ) * W * L) * (-(α : ℂ) * W + Z)‖
        ≤ ‖(α : ℂ) * W * ((α : ℂ) * L + 1)‖ + ‖(1 + (α : ℂ) * W * L) * (-(α : ℂ) * W + Z)‖ :=
          norm_add_le _ _
      _ = ‖(α : ℂ) * W * ((α : ℂ) * L + 1)‖ + ‖1 + (α : ℂ) * W * L‖ * ‖-(α : ℂ) * W + Z‖ := by
          congr 1; exact norm_mul _ _
      _ ≤ 24 * R + (11 * R) * ((4 + t) * R) := by linarith
      _ ≤ 24 * R ^ 2 + (11 * R) * ((4 + t) * R) := by linarith
      _ = (68 + 11 * t) * R ^ 2 := by ring
  have hT3 : ‖1 + W * ((α : ℂ) * L - 1)‖ ≤ 13 * R := by
    have h1 : 1 + W * ((α : ℂ) * L - 1) = (1 + (α : ℂ) * (W * L)) + (-W) := by ring
    rw [h1]
    calc ‖(1 + (α : ℂ) * (W * L)) + (-W)‖
        ≤ ‖1 + (α : ℂ) * (W * L)‖ + ‖-W‖ := norm_add_le _ _
      _ ≤ (‖(1 : ℂ)‖ + ‖(α : ℂ) * (W * L)‖) + ‖W‖ := by
          rw [norm_neg]; linarith [norm_add_le (1 : ℂ) ((α : ℂ) * (W * L))]
      _ = 1 + ‖(α : ℂ)‖ * (‖W‖ * ‖L‖) + ‖W‖ := by rw [norm_one, norm_mul, norm_mul]
      _ ≤ 1 + 10 * R + 2 * R := by linarith
      _ ≤ 13 * R := by linarith
  have hT4 : ‖(α : ℂ) * W * ((α : ℂ) * L) + (1 + W * ((α : ℂ) * L - 1)) * Z‖ ≤
      (20 + 13 * t) * R ^ 2 := by
    have h2 : (α : ℂ) * W * ((α : ℂ) * L) = (α : ℂ) * (α : ℂ) * (W * L) := by ring
    have hprod : ‖1 + W * ((α : ℂ) * L - 1)‖ * (t * r) ≤ (13 * R) * (t * R) :=
      mul_le_mul hT3 (by nlinarith) (by positivity) (by positivity)
    have hRleR2 : R ≤ R ^ 2 := by nlinarith
    calc ‖(α : ℂ) * W * ((α : ℂ) * L) + (1 + W * ((α : ℂ) * L - 1)) * Z‖
        ≤ ‖(α : ℂ) * W * ((α : ℂ) * L)‖ + ‖(1 + W * ((α : ℂ) * L - 1)) * Z‖ := norm_add_le _ _
      _ = ‖(α : ℂ)‖ * ‖(α : ℂ)‖ * (‖W‖ * ‖L‖) + ‖1 + W * ((α : ℂ) * L - 1)‖ * (t * r) := by
          rw [h2, norm_mul, norm_mul, norm_mul, norm_mul, hZ]
      _ ≤ 20 * R + (13 * R) * (t * R) := by linarith
      _ ≤ 20 * R ^ 2 + (13 * R) * (t * R) := by linarith
      _ = (20 + 13 * t) * R ^ 2 := by ring
  have hRleR2 : R ≤ R ^ 2 := by nlinarith
  have hsum : ‖1 + (α : ℂ) * W * L‖ +
      ‖(α : ℂ) * W * ((α : ℂ) * L + 1) + (1 + (α : ℂ) * W * L) * (-(α : ℂ) * W + Z)‖ +
      ‖1 + W * ((α : ℂ) * L - 1)‖ +
      ‖(α : ℂ) * W * ((α : ℂ) * L) + (1 + W * ((α : ℂ) * L - 1)) * Z‖ ≤
      (112 + 24 * t) * R ^ 2 := by
    linarith
  have hR2 : R ^ 2 ≤ 2 * (1 + r ^ (6 : ℕ)) := by
    dsimp only [R]
    have hsq : 0 ≤ (1 - r ^ (3 : ℕ)) ^ 2 := sq_nonneg _
    have h6 : (r ^ (3 : ℕ)) ^ 2 = r ^ (6 : ℕ) := by ring
    linarith
  have hexp_split : Real.exp (-(2 * c * r)) = Real.exp (-(c * r)) * Real.exp (-(c * r)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hr6 : r ^ (6 : ℕ) * Real.exp (-(c * r)) ≤ (6 / c) ^ (6 : ℕ) := by
    have h := pow_mul_exp_neg_le (n := 6) (c := c) hc hr.le
    simpa using h
  have he1 : Real.exp (-(c * r)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hR2e : R ^ 2 * Real.exp (-(c * r)) ≤ 2 * (1 + (6 / c) ^ 6) := by
    have h1 := mul_le_mul_of_nonneg_right hR2 (Real.exp_pos (-(c * r))).le
    linarith
  rw [hexp_split, ← mul_assoc]
  have hstep1 : (‖1 + (α : ℂ) * W * L‖ +
      ‖(α : ℂ) * W * ((α : ℂ) * L + 1) + (1 + (α : ℂ) * W * L) * (-(α : ℂ) * W + Z)‖ +
      ‖1 + W * ((α : ℂ) * L - 1)‖ +
      ‖(α : ℂ) * W * ((α : ℂ) * L) + (1 + W * ((α : ℂ) * L - 1)) * Z‖) * Real.exp (-(c * r)) ≤
      (112 + 24 * t) * (R ^ 2 * Real.exp (-(c * r))) := by
    have := mul_le_mul_of_nonneg_right hsum (Real.exp_pos (-(c * r))).le
    linarith
  have hstep2 : (112 + 24 * t) * (R ^ 2 * Real.exp (-(c * r))) ≤
      300 * (1 + t) * (1 + (6 / c) ^ 6) := by
    have h1 : 112 + 24 * t ≤ 150 * (1 + t) := by linarith
    have h2 : (112 + 24 * t) * (R ^ 2 * Real.exp (-(c * r))) ≤
        (150 * (1 + t)) * (2 * (1 + (6 / c) ^ 6)) :=
      mul_le_mul h1 hR2e (by positivity) (by positivity)
    linarith
  exact mul_le_mul_of_nonneg_right (le_trans hstep1 hstep2) (Real.exp_pos (-(c * r))).le

/-- Along `θ = 0`, `Re(∫_0^∞ ΨRay(L r 0) dr) = H t α`. -/
lemma H_eq_ray_zero {t α : ℝ} (ht : 0 ≤ t) (hα : α ∈ Ioo (1 : ℝ) 2) :
    H t α = (∫ r in Ioi (0 : ℝ), ΨRay t α (Real.log r : ℂ) * Complex.exp (Complex.I * (0 : ℝ))).re := by
  have heq : ∀ r ∈ Ioi (0 : ℝ),
      (ΨRay t α (Real.log r : ℂ) * Complex.exp (Complex.I * (0 : ℝ))).re =
        Real.exp (-(r ^ α)) * (1 + α * r ^ α * Real.log r) * Real.cos (r * t) := by
    intro r hr
    simp only [ΨRay, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    have hW : Complex.exp ((α : ℂ) * (Real.log r : ℂ)) = ((r ^ α : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, mul_comm, ← Real.rpow_def_of_pos hr α]
    have hZ : Complex.exp (Real.log r : ℂ) = (r : ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_log hr]
    rw [hW, hZ, Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    have hIt : Complex.exp (Complex.I * (t : ℂ) * (r : ℂ)) =
        ((Real.cos (r * t) : ℝ) : ℂ) + ((Real.sin (r * t) : ℝ) : ℂ) * Complex.I := by
      have : Complex.I * (t : ℂ) * (r : ℂ) = ((r * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [hIt]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.one_re,
      Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hint : IntegrableOn (fun r : ℝ => ΨRay t α (Real.log r : ℂ) * Complex.exp (Complex.I * (0 : ℝ))) (Ioi 0) := by
    set C0 : ℝ := Real.exp 1 * (300 * (1 + t) * (1 + (6 / (1 / 2 : ℝ)) ^ 6))
    refine (const_mul_exp_neg_integrableOn (by norm_num : (0 : ℝ) < 1 / 2) C0).mono' ?_ ?_
    · have hcL : ContinuousOn (fun r : ℝ => (Real.log r : ℂ)) (Ioi 0) :=
        Complex.continuous_ofReal.continuousOn.comp (continuousOn_id.log (fun x hx => ne_of_gt hx)) (mapsTo_univ _ _)
      have hcΨ : Continuous (ΨRay t α) := by unfold ΨRay; fun_prop
      exact ((hcΨ.continuousOn.comp hcL (mapsTo_univ _ _)).mul continuousOn_const).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, ΨRay]
      rw [norm_mul, Complex.norm_exp, Complex.add_re, Complex.neg_re]
      have hL0 : ((Real.log r : ℂ)) = (Real.log r : ℂ) + Complex.I * ((0 : ℝ) : ℂ) := by simp
      rw [hL0, re_cexp_mul_L hr, re_I_mul_t_mul_cexp_L hr]
      simp only [mul_zero, Real.cos_zero, mul_one, Real.sin_zero, neg_zero, add_zero]
      have hre := rpow_exp_bound hr hα.1.le
      have hpoly := poly_log_exp_bound (c := 1 / 2) (by norm_num) hr hα.1.le hα.2.le
        (by rw [abs_zero]; exact Real.pi_pos.le) ht
      have heq_exp : Real.exp (-(2 * (1 / 2 : ℝ) * r)) = Real.exp (-r) := by congr 1; ring
      rw [heq_exp] at hpoly
      have hpart : ‖1 + (α : ℂ) * Complex.exp ((α : ℂ) * ((Real.log r : ℂ) + Complex.I * (0 : ℝ))) *
          ((Real.log r : ℂ) + Complex.I * (0 : ℝ))‖ * Real.exp (-r) ≤
        (300 * (1 + t) * (1 + (6 / (1 / 2 : ℝ)) ^ 6)) * Real.exp (-((1 / 2 : ℝ) * r)) := by
        have hnn : 0 ≤ Real.exp (-r) := (Real.exp_pos _).le
        have hle_sum : ‖1 + (α : ℂ) * Complex.exp ((α : ℂ) * ((Real.log r : ℂ) + Complex.I * (0 : ℝ))) *
            ((Real.log r : ℂ) + Complex.I * (0 : ℝ))‖ ≤
          ‖1 + (α : ℂ) * Complex.exp ((α : ℂ) * ((Real.log r : ℂ) + Complex.I * (0 : ℝ))) *
            ((Real.log r : ℂ) + Complex.I * (0 : ℝ))‖ +
          ‖(α : ℂ) * Complex.exp ((α : ℂ) * ((Real.log r : ℂ) + Complex.I * (0 : ℝ))) *
            ((α : ℂ) * ((Real.log r : ℂ) + Complex.I * (0 : ℝ)) + 1) +
            (1 + (α : ℂ) * Complex.exp ((α : ℂ) * ((Real.log r : ℂ) + Complex.I * (0 : ℝ))) *
              ((Real.log r : ℂ) + Complex.I * (0 : ℝ))) *
            (-(α : ℂ) * Complex.exp ((α : ℂ) * ((Real.log r : ℂ) + Complex.I * (0 : ℝ))) +
              Complex.I * (t : ℂ) * Complex.exp ((Real.log r : ℂ) + Complex.I * (0 : ℝ)))‖ +
          ‖1 + Complex.exp ((α : ℂ) * ((Real.log r : ℂ) + Complex.I * (0 : ℝ))) *
            ((α : ℂ) * ((Real.log r : ℂ) + Complex.I * (0 : ℝ)) - 1)‖ +
          ‖(α : ℂ) * Complex.exp ((α : ℂ) * ((Real.log r : ℂ) + Complex.I * (0 : ℝ))) *
            ((α : ℂ) * ((Real.log r : ℂ) + Complex.I * (0 : ℝ))) +
            (1 + Complex.exp ((α : ℂ) * ((Real.log r : ℂ) + Complex.I * (0 : ℝ))) *
              ((α : ℂ) * ((Real.log r : ℂ) + Complex.I * (0 : ℝ)) - 1)) *
            (Complex.I * (t : ℂ) * Complex.exp ((Real.log r : ℂ) + Complex.I * (0 : ℝ)))‖ := by
          linarith [norm_nonneg ((α : ℂ) * Complex.exp ((α : ℂ) * ((Real.log r : ℂ) + Complex.I * (0 : ℝ))) *
            ((α : ℂ) * ((Real.log r : ℂ) + Complex.I * (0 : ℝ)) + 1) +
            (1 + (α : ℂ) * Complex.exp ((α : ℂ) * ((Real.log r : ℂ) + Complex.I * (0 : ℝ))) *
              ((Real.log r : ℂ) + Complex.I * (0 : ℝ))) *
            (-(α : ℂ) * Complex.exp ((α : ℂ) * ((Real.log r : ℂ) + Complex.I * (0 : ℝ))) +
              Complex.I * (t : ℂ) * Complex.exp ((Real.log r : ℂ) + Complex.I * (0 : ℝ)))),
            norm_nonneg (1 + Complex.exp ((α : ℂ) * ((Real.log r : ℂ) + Complex.I * (0 : ℝ))) *
              ((α : ℂ) * ((Real.log r : ℂ) + Complex.I * (0 : ℝ)) - 1)),
            norm_nonneg ((α : ℂ) * Complex.exp ((α : ℂ) * ((Real.log r : ℂ) + Complex.I * (0 : ℝ))) *
              ((α : ℂ) * ((Real.log r : ℂ) + Complex.I * (0 : ℝ))) +
              (1 + Complex.exp ((α : ℂ) * ((Real.log r : ℂ) + Complex.I * (0 : ℝ))) *
                ((α : ℂ) * ((Real.log r : ℂ) + Complex.I * (0 : ℝ)) - 1)) *
              (Complex.I * (t : ℂ) * Complex.exp ((Real.log r : ℂ) + Complex.I * (0 : ℝ))))]
        exact le_trans (mul_le_mul_of_nonneg_right hle_sum hnn) hpoly
      calc ‖1 + (α : ℂ) * Complex.exp ((α : ℂ) * ((Real.log r : ℂ) + Complex.I * (0 : ℝ))) *
              ((Real.log r : ℂ) + Complex.I * (0 : ℝ))‖ * Real.exp (-(r ^ α))
          ≤ ‖1 + (α : ℂ) * Complex.exp ((α : ℂ) * ((Real.log r : ℂ) + Complex.I * (0 : ℝ))) *
              ((Real.log r : ℂ) + Complex.I * (0 : ℝ))‖ * (Real.exp 1 * Real.exp (-r)) :=
            mul_le_mul_of_nonneg_left hre (norm_nonneg _)
        _ = Real.exp 1 * (‖1 + (α : ℂ) * Complex.exp ((α : ℂ) * ((Real.log r : ℂ) + Complex.I * (0 : ℝ))) *
              ((Real.log r : ℂ) + Complex.I * (0 : ℝ))‖ * Real.exp (-r)) := by ring
        _ ≤ Real.exp 1 * ((300 * (1 + t) * (1 + (6 / (1 / 2 : ℝ)) ^ 6)) * Real.exp (-((1 / 2 : ℝ) * r))) :=
            mul_le_mul_of_nonneg_left hpart (Real.exp_pos _).le
        _ = C0 * Real.exp (-((1 / 2 : ℝ) * r)) := by dsimp only [C0]; ring
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
  simp only [Complex.reCLM_apply]
  exact setIntegral_congr_fun measurableSet_Ioi (fun r hr => (heq r hr).symm)

/-- Extract `ΨRay` and `ΨRay'` bounds from `poly_log_exp_bound` using only `hE_ray`. -/
lemma ΨRay_bounds {c r α θ t : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hα1 : 1 ≤ α) (hα2 : α ≤ 2) (hθ : |θ| ≤ Real.pi) (ht : 0 ≤ t)
    {M : ℝ} (hM : 0 ≤ M)
    (hE_ray : ‖Complex.exp (-Complex.exp ((α : ℂ) * ((Real.log r : ℂ) + Complex.I * θ)) +
        Complex.I * (t : ℂ) * Complex.exp ((Real.log r : ℂ) + Complex.I * θ))‖ ≤
        M * Real.exp (-(2 * c * r))) :
    let L : ℂ := (Real.log r : ℂ) + Complex.I * θ
    let C : ℝ := M * (300 * (1 + t) * (1 + (6 / c) ^ 6))
    ‖ΨRay t α L‖ ≤ C * Real.exp (-(c * r)) ∧
    ‖ΨRay' t α L‖ ≤ C * Real.exp (-(c * r)) := by
  intro L C
  have hpoly := poly_log_exp_bound hc hr hα1 hα2 hθ ht
  set K := 300 * (1 + t) * (1 + (6 / c) ^ 6)
  set A1 := ‖1 + (α : ℂ) * Complex.exp ((α : ℂ) * L) * L‖
  set A2 := ‖(α : ℂ) * Complex.exp ((α : ℂ) * L) * ((α : ℂ) * L + 1) +
      (1 + (α : ℂ) * Complex.exp ((α : ℂ) * L) * L) *
      (-(α : ℂ) * Complex.exp ((α : ℂ) * L) + Complex.I * (t : ℂ) * Complex.exp L)‖
  set A3 := ‖1 + Complex.exp ((α : ℂ) * L) * ((α : ℂ) * L - 1)‖
  set A4 := ‖(α : ℂ) * Complex.exp ((α : ℂ) * L) * ((α : ℂ) * L) +
      (1 + Complex.exp ((α : ℂ) * L) * ((α : ℂ) * L - 1)) * (Complex.I * (t : ℂ) * Complex.exp L)‖
  have hA1 : 0 ≤ A1 := norm_nonneg _
  have hA2 : 0 ≤ A2 := norm_nonneg _
  have hA3 : 0 ≤ A3 := norm_nonneg _
  have hA4 : 0 ≤ A4 := norm_nonneg _
  have hfin : ∀ a : ℝ, a ≤ A1 + A2 + A3 + A4 →
      a * (M * Real.exp (-(2 * c * r))) ≤ C * Real.exp (-(c * r)) := by
    intro a ha
    have h1 : a * Real.exp (-(2 * c * r)) ≤ K * Real.exp (-(c * r)) :=
      le_trans (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le) hpoly
    calc a * (M * Real.exp (-(2 * c * r)))
        = M * (a * Real.exp (-(2 * c * r))) := by ring
      _ ≤ M * (K * Real.exp (-(c * r))) := mul_le_mul_of_nonneg_left h1 hM
      _ = C * Real.exp (-(c * r)) := by dsimp only [C, K]; ring
  exact ⟨by dsimp only [ΨRay]; rw [norm_mul]; exact le_trans (mul_le_mul_of_nonneg_left hE_ray hA1) (hfin A1 (by linarith)),
         by dsimp only [ΨRay']; rw [norm_mul]; exact le_trans (mul_le_mul_of_nonneg_left hE_ray hA2) (hfin A2 (by linarith))⟩

/-- Extract `ΨLin` and `ΨLin'` bounds from `poly_log_exp_bound` using only `hE_lin`. -/
lemma ΨLin_bounds {c r α θ t : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hα1 : 1 ≤ α) (hα2 : α ≤ 2) (hθ : |θ| ≤ Real.pi) (ht : 0 ≤ t)
    {M : ℝ} (hM : 0 ≤ M)
    (hE_lin : ‖Complex.exp (Complex.I * (t : ℂ) * Complex.exp ((Real.log r : ℂ) + Complex.I * θ))‖ ≤
        M * Real.exp (-(2 * c * r))) :
    let L : ℂ := (Real.log r : ℂ) + Complex.I * θ
    let C : ℝ := M * (300 * (1 + t) * (1 + (6 / c) ^ 6))
    ‖ΨLin t α L‖ ≤ C * Real.exp (-(c * r)) ∧
    ‖ΨLin' t α L‖ ≤ C * Real.exp (-(c * r)) := by
  intro L C
  have hpoly := poly_log_exp_bound hc hr hα1 hα2 hθ ht
  set K := 300 * (1 + t) * (1 + (6 / c) ^ 6)
  set A1 := ‖1 + (α : ℂ) * Complex.exp ((α : ℂ) * L) * L‖
  set A2 := ‖(α : ℂ) * Complex.exp ((α : ℂ) * L) * ((α : ℂ) * L + 1) +
      (1 + (α : ℂ) * Complex.exp ((α : ℂ) * L) * L) *
      (-(α : ℂ) * Complex.exp ((α : ℂ) * L) + Complex.I * (t : ℂ) * Complex.exp L)‖
  set A3 := ‖1 + Complex.exp ((α : ℂ) * L) * ((α : ℂ) * L - 1)‖
  set A4 := ‖(α : ℂ) * Complex.exp ((α : ℂ) * L) * ((α : ℂ) * L) +
      (1 + Complex.exp ((α : ℂ) * L) * ((α : ℂ) * L - 1)) * (Complex.I * (t : ℂ) * Complex.exp L)‖
  have hA1 : 0 ≤ A1 := norm_nonneg _
  have hA2 : 0 ≤ A2 := norm_nonneg _
  have hA3 : 0 ≤ A3 := norm_nonneg _
  have hA4 : 0 ≤ A4 := norm_nonneg _
  have hfin : ∀ a : ℝ, a ≤ A1 + A2 + A3 + A4 →
      a * (M * Real.exp (-(2 * c * r))) ≤ C * Real.exp (-(c * r)) := by
    intro a ha
    have h1 : a * Real.exp (-(2 * c * r)) ≤ K * Real.exp (-(c * r)) :=
      le_trans (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le) hpoly
    calc a * (M * Real.exp (-(2 * c * r)))
        = M * (a * Real.exp (-(2 * c * r))) := by ring
      _ ≤ M * (K * Real.exp (-(c * r))) := mul_le_mul_of_nonneg_left h1 hM
      _ = C * Real.exp (-(c * r)) := by dsimp only [C, K]; ring
  exact ⟨by dsimp only [ΨLin]; rw [norm_mul]; exact le_trans (mul_le_mul_of_nonneg_left hE_lin hA3) (hfin A3 (by linarith)),
         by dsimp only [ΨLin']; rw [norm_mul]; exact le_trans (mul_le_mul_of_nonneg_left hE_lin hA4) (hfin A4 (by linarith))⟩

/-- Helper: `r * f r → 0` at `0⁺` and `∞` whenever `‖f r‖ ≤ C * exp(-c * r)` (`c > 0, C ≥ 0`). -/
lemma tendsto_mul_zero_and_top_of_exp_bound {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) {f : ℝ → ℂ}
    (hf : ∀ r ∈ Ioi (0 : ℝ), ‖f r‖ ≤ C * Real.exp (-(c * r))) :
    Tendsto (fun r : ℝ => (r : ℂ) * f r) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun r : ℝ => (r : ℂ) * f r) atTop (𝓝 0) := by
  constructor
  · refine squeeze_zero_norm' ?_
      (show Tendsto (fun r : ℝ => r * C) (𝓝[>] 0) (𝓝 0) by
        have h : Continuous (fun r : ℝ => r * C) := by fun_prop
        simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : 0 < r := hr
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    have hb := hf r hr
    have he : Real.exp (-(c * r)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h1 : C * Real.exp (-(c * r)) ≤ C := by nlinarith
    exact mul_le_mul_of_nonneg_left (le_trans hb h1) hr0.le
  · refine squeeze_zero_norm' ?_
      (show Tendsto (fun r : ℝ => (C / c) * ((c * r) * Real.exp (-(c * r)))) atTop (𝓝 0) by
        have h1 : Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) := by
          simpa [Real.exp_neg, div_eq_mul_inv] using
            Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have h2 : Tendsto (fun r : ℝ => (c * r) * Real.exp (-(c * r))) atTop (𝓝 0) :=
          h1.comp (tendsto_id.const_mul_atTop hc)
        simpa using h2.const_mul (C / c))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    have hb := hf r hr
    have heq : r * (C * Real.exp (-(c * r))) = (C / c) * ((c * r) * Real.exp (-(c * r))) := by
      field_simp
    rw [← heq]
    exact mul_le_mul_of_nonneg_left hb hr.le

/-- Rotate `H(t, α)` from `θ = 0` to `θ = π / 6` (valid for ALL `t ≥ 0, α ∈ (1, 2)`). -/
lemma H_eq_ray_pi_div_six {t α : ℝ} (ht : 0 ≤ t) (hα : α ∈ Ioo (1 : ℝ) 2) :
    H t α = (∫ r in Ioi (0 : ℝ),
      ΨRay t α ((Real.log r : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ))).re := by
  have hpi6 : (0 : ℝ) ≤ Real.pi / 6 := by positivity
  set C : ℝ := Real.exp (1 / 2) * (300 * (1 + t) * (1 + (6 / (1 / 4 : ℝ)) ^ 6))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hE_le : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 6), ∀ r ∈ Ioi (0 : ℝ),
      ‖Complex.exp (-Complex.exp ((α : ℂ) * ((Real.log r : ℂ) + Complex.I * θ)) +
        Complex.I * (t : ℂ) * Complex.exp ((Real.log r : ℂ) + Complex.I * θ))‖ ≤
      Real.exp (1 / 2) * Real.exp (-(2 * (1 / 4 : ℝ) * r)) := by
    intro θ hθ r hr
    have hr0 : 0 < r := hr
    rw [Complex.norm_exp, Complex.add_re, Complex.neg_re, re_cexp_mul_L hr0, re_I_mul_t_mul_cexp_L hr0]
    have hαθ0 : 0 ≤ α * θ := mul_nonneg (by linarith [hα.1]) hθ.1
    have hαθ1 : α * θ ≤ Real.pi / 3 := by nlinarith [hα.1, hα.2, hθ.1, hθ.2]
    have hcos : (1 / 2 : ℝ) ≤ Real.cos (α * θ) := by
      rw [← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos.antitoneOn ⟨hαθ0, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hαθ1
    have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hrα : Real.exp (-(r ^ α / 2)) ≤ Real.exp (1 / 2) * Real.exp (-(r / 2)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      by_cases hr1 : r ≤ 1
      · linarith [Real.rpow_nonneg hr0.le α]
      · push Not at hr1
        have : r ≤ r ^ α := by
          calc r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
            _ ≤ r ^ α := Real.rpow_le_rpow_of_exponent_le hr1.le hα.1.le
        linarith
    have hle : -(r ^ α * Real.cos (α * θ)) + -(t * r * Real.sin θ) ≤ -(r ^ α / 2) := by
      nlinarith [Real.rpow_pos_of_pos hr0 α, mul_nonneg ht hr0.le]
    calc Real.exp (-(r ^ α * Real.cos (α * θ)) + -(t * r * Real.sin θ))
        ≤ Real.exp (-(r ^ α / 2)) := Real.exp_le_exp.mpr hle
      _ ≤ Real.exp (1 / 2) * Real.exp (-(r / 2)) := hrα
      _ = Real.exp (1 / 2) * Real.exp (-(2 * (1 / 4 : ℝ) * r)) := by congr 2; ring
  have hΨ_b : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 6), ∀ r ∈ Ioi (0 : ℝ),
      ‖ΨRay t α ((Real.log r : ℂ) + Complex.I * θ)‖ ≤ C * Real.exp (-((1 / 4 : ℝ) * r)) ∧
      ‖ΨRay' t α ((Real.log r : ℂ) + Complex.I * θ)‖ ≤ C * Real.exp (-((1 / 4 : ℝ) * r)) := by
    intro θ hθ r hr
    have hθpi : |θ| ≤ Real.pi := by rw [abs_of_nonneg hθ.1]; linarith [hθ.2, Real.pi_pos]
    exact ΨRay_bounds (c := 1 / 4) (by norm_num) hr hα.1.le hα.2.le hθpi ht
      (Real.exp_pos (1 / 2 : ℝ)).le (hE_le θ hθ r hr)
  have hrot := ray_rotation_re_of_holomorphic hpi6 (hasDerivAt_ΨRay t α) (by unfold ΨRay'; fun_prop)
    (const_mul_exp_neg_integrableOn (by norm_num : (0 : ℝ) < 1 / 4) C)
    (fun θ hθ r hr => (hΨ_b θ hθ r hr).1)
    (fun θ hθ r hr => (hΨ_b θ ⟨hθ.1.le, hθ.2.le⟩ r hr).2)
    (fun θ hθ => (tendsto_mul_zero_and_top_of_exp_bound (by norm_num : (0 : ℝ) < 1 / 4) hC
      (fun r hr => (hΨ_b θ ⟨hθ.1.le, hθ.2.le⟩ r hr).1)).1)
    (fun θ hθ => (tendsto_mul_zero_and_top_of_exp_bound (by norm_num : (0 : ℝ) < 1 / 4) hC
      (fun r hr => (hΨ_b θ ⟨hθ.1.le, hθ.2.le⟩ r hr).1)).2)
  rw [H_eq_ray_zero ht hα]
  simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hrot

/-- Rotate `H(t, α)` from `θ = π / 6` to `θ = π / (2 α)` (valid for ALL `t > 0, α ∈ (1, 2)`). -/
lemma H_eq_ray_pi_div_two_mul {t α : ℝ} (ht : 0 < t) (hα : α ∈ Ioo (1 : ℝ) 2) :
    H t α = (∫ r in Ioi (0 : ℝ),
      ΨRay t α ((Real.log r : ℂ) + Complex.I * ((Real.pi / (2 * α) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Real.pi / (2 * α) : ℝ) : ℂ))).re := by
  have hα0 : 0 < α := by linarith [hα.1]
  have hab : Real.pi / 6 ≤ Real.pi / (2 * α) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [hα.2, Real.pi_pos]
  set c : ℝ := t / 4
  have hc : 0 < c := by dsimp only [c]; positivity
  set C : ℝ := 1 * (300 * (1 + t) * (1 + (6 / c) ^ 6))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hE_le : ∀ θ ∈ Icc (Real.pi / 6) (Real.pi / (2 * α)), ∀ r ∈ Ioi (0 : ℝ),
      ‖Complex.exp (-Complex.exp ((α : ℂ) * ((Real.log r : ℂ) + Complex.I * θ)) +
        Complex.I * (t : ℂ) * Complex.exp ((Real.log r : ℂ) + Complex.I * θ))‖ ≤
      1 * Real.exp (-(2 * c * r)) := by
    intro θ hθ r hr
    have hr0 : 0 < r := hr
    rw [one_mul, Complex.norm_exp, Complex.add_re, Complex.neg_re, re_cexp_mul_L hr0,
      re_I_mul_t_mul_cexp_L hr0]
    have hαθ0 : 0 ≤ α * θ := mul_nonneg hα0.le (by linarith [hθ.1, Real.pi_pos])
    have hαθ1 : α * θ ≤ Real.pi / 2 := by
      have := mul_le_mul_of_nonneg_left hθ.2 hα0.le
      have hsimp : α * (Real.pi / (2 * α)) = Real.pi / 2 := by field_simp
      linarith
    have hcos : 0 ≤ Real.cos (α * θ) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hαθ1⟩
    have hθ_hi : θ ≤ Real.pi / 2 := by
      have : Real.pi / (2 * α) ≤ Real.pi / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [hα.1, Real.pi_pos]
      linarith [hθ.2]
    have hsin : (1 / 2 : ℝ) ≤ Real.sin θ := by
      rw [← Real.sin_pi_div_six]
      exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [hθ.1, Real.pi_pos], hθ_hi⟩ hθ.1
    apply Real.exp_le_exp.mpr
    dsimp only [c]
    nlinarith [Real.rpow_pos_of_pos hr0 α, mul_pos ht hr0]
  have hΨ_b : ∀ θ ∈ Icc (Real.pi / 6) (Real.pi / (2 * α)), ∀ r ∈ Ioi (0 : ℝ),
      ‖ΨRay t α ((Real.log r : ℂ) + Complex.I * θ)‖ ≤ C * Real.exp (-(c * r)) ∧
      ‖ΨRay' t α ((Real.log r : ℂ) + Complex.I * θ)‖ ≤ C * Real.exp (-(c * r)) := by
    intro θ hθ r hr
    have hθ0 : 0 ≤ θ := by linarith [hθ.1, Real.pi_pos]
    have hθ_hi : θ ≤ Real.pi := by
      have : Real.pi / (2 * α) ≤ Real.pi / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [hα.1, Real.pi_pos]
      linarith [hθ.2, Real.pi_pos]
    have hθpi : |θ| ≤ Real.pi := by rwa [abs_of_nonneg hθ0]
    exact ΨRay_bounds hc hr hα.1.le hα.2.le hθpi ht.le (by norm_num) (hE_le θ hθ r hr)
  have hrot := ray_rotation_re_of_holomorphic hab (hasDerivAt_ΨRay t α) (by unfold ΨRay'; fun_prop)
    (const_mul_exp_neg_integrableOn hc C)
    (fun θ hθ r hr => (hΨ_b θ hθ r hr).1)
    (fun θ hθ r hr => (hΨ_b θ ⟨hθ.1.le, hθ.2.le⟩ r hr).2)
    (fun θ hθ => (tendsto_mul_zero_and_top_of_exp_bound hc hC
      (fun r hr => (hΨ_b θ ⟨hθ.1.le, hθ.2.le⟩ r hr).1)).1)
    (fun θ hθ => (tendsto_mul_zero_and_top_of_exp_bound hc hC
      (fun r hr => (hΨ_b θ ⟨hθ.1.le, hθ.2.le⟩ r hr).1)).2)
  rw [H_eq_ray_pi_div_six ht.le hα, hrot]

/-- Rotate the linearized integral `ΨLin` from `θ = π / (2 α)` to `θ = π / 2` (`t > 0, α ∈ (1, 2)`). -/
lemma linear_ray_rotation {t α : ℝ} (ht : 0 < t) (hα : α ∈ Ioo (1 : ℝ) 2) :
    (∫ r in Ioi (0 : ℝ),
      ΨLin t α ((Real.log r : ℂ) + Complex.I * ((Real.pi / (2 * α) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Real.pi / (2 * α) : ℝ) : ℂ))).re =
    (∫ r in Ioi (0 : ℝ),
      ΨLin t α ((Real.log r : ℂ) + Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ))).re := by
  have hα0 : 0 < α := by linarith [hα.1]
  have hab : Real.pi / (2 * α) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hα.1, Real.pi_pos]
  have hpi6 : Real.pi / 6 ≤ Real.pi / (2 * α) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [hα.2, Real.pi_pos]
  set c : ℝ := t / 4
  have hc : 0 < c := by dsimp only [c]; positivity
  set C : ℝ := 1 * (300 * (1 + t) * (1 + (6 / c) ^ 6))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hE_le : ∀ θ ∈ Icc (Real.pi / (2 * α)) (Real.pi / 2), ∀ r ∈ Ioi (0 : ℝ),
      ‖Complex.exp (Complex.I * (t : ℂ) * Complex.exp ((Real.log r : ℂ) + Complex.I * θ))‖ ≤
      1 * Real.exp (-(2 * c * r)) := by
    intro θ hθ r hr
    have hr0 : 0 < r := hr
    rw [one_mul, Complex.norm_exp, re_I_mul_t_mul_cexp_L hr0]
    have hsin : (1 / 2 : ℝ) ≤ Real.sin θ := by
      rw [← Real.sin_pi_div_six]
      exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [hθ.1, hpi6, Real.pi_pos], hθ.2⟩ (by linarith [hθ.1, hpi6])
    apply Real.exp_le_exp.mpr
    dsimp only [c]
    nlinarith [mul_pos ht hr0]
  have hΨ_b : ∀ θ ∈ Icc (Real.pi / (2 * α)) (Real.pi / 2), ∀ r ∈ Ioi (0 : ℝ),
      ‖ΨLin t α ((Real.log r : ℂ) + Complex.I * θ)‖ ≤ C * Real.exp (-(c * r)) ∧
      ‖ΨLin' t α ((Real.log r : ℂ) + Complex.I * θ)‖ ≤ C * Real.exp (-(c * r)) := by
    intro θ hθ r hr
    have hθ0 : 0 ≤ θ := by linarith [hθ.1, hpi6, Real.pi_pos]
    have hθpi : |θ| ≤ Real.pi := by rw [abs_of_nonneg hθ0]; linarith [hθ.2, Real.pi_pos]
    exact ΨLin_bounds hc hr hα.1.le hα.2.le hθpi ht.le (by norm_num) (hE_le θ hθ r hr)
  exact ray_rotation_re_of_holomorphic hab (hasDerivAt_ΨLin t α) (by unfold ΨLin'; fun_prop)
    (const_mul_exp_neg_integrableOn hc C)
    (fun θ hθ r hr => (hΨ_b θ hθ r hr).1)
    (fun θ hθ r hr => (hΨ_b θ ⟨hθ.1.le, hθ.2.le⟩ r hr).2)
    (fun θ hθ => (tendsto_mul_zero_and_top_of_exp_bound hc hC
      (fun r hr => (hΨ_b θ ⟨hθ.1.le, hθ.2.le⟩ r hr).1)).1)
    (fun θ hθ => (tendsto_mul_zero_and_top_of_exp_bound hc hC
      (fun r hr => (hΨ_b θ ⟨hθ.1.le, hθ.2.le⟩ r hr).1)).2)

/-! ### Section 3: Elementary Analytical Tail Bound for `t ≥ 10`, `α ∈ (1, 2)` (Zero `Real.Gamma`) -/

noncomputable def G (p : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), u ^ p * Real.exp (-u)

lemma integrableOn_rpow_mul_exp_neg {p : ℝ} (hp : 0 ≤ p) :
    IntegrableOn (fun u : ℝ => u ^ p * Real.exp (-u)) (Ioi (0 : ℝ)) := by
  set n : ℕ := Nat.ceil p
  have hpn : p ≤ (n : ℝ) := Nat.le_ceil p
  set C : ℝ := 1 + ((n : ℝ) / (1 / 2 : ℝ)) ^ n
  refine (const_mul_exp_neg_integrableOn (by norm_num : (0 : ℝ) < 1 / 2) C).mono' ?_ ?_
  · have hc : ContinuousOn (fun u : ℝ => u ^ p) (Ioi (0 : ℝ)) :=
      ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl (ne_of_gt hx))
    exact (hc.mul (Real.continuous_exp.comp continuous_neg).continuousOn).aestronglyMeasurable
      measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hu0.le p) (Real.exp_pos _).le)]
    have hsplit : Real.exp (-u) = Real.exp (-((1 / 2 : ℝ) * u)) * Real.exp (-((1 / 2 : ℝ) * u)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    by_cases hu1 : u ≤ 1
    · have hup : u ^ p ≤ 1 := Real.rpow_le_one hu0.le hu1 hp
      have he1 : Real.exp (-((1 / 2 : ℝ) * u)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hC1 : 1 ≤ C := by dsimp only [C]; linarith [show (0 : ℝ) ≤ ((n : ℝ) / (1 / 2 : ℝ)) ^ n by positivity]
      nlinarith [Real.exp_pos (-((1 / 2 : ℝ) * u))]
    · push Not at hu1
      have hup : u ^ p ≤ u ^ n := by
        calc u ^ p ≤ u ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1.le hpn
          _ = u ^ n := Real.rpow_natCast u n
      have hpn_b := pow_mul_exp_neg_le (n := n) (c := (1 : ℝ) / 2) (by norm_num) hu0.le
      have h1 : u ^ p * Real.exp (-((1 / 2 : ℝ) * u)) ≤ u ^ n * Real.exp (-((1 / 2 : ℝ) * u)) :=
        mul_le_mul_of_nonneg_right hup (Real.exp_pos _).le
      dsimp only [C]
      linarith

lemma integrableOn_rpow_log_mul_exp_neg {p : ℝ} (hp : 1 ≤ p) :
    IntegrableOn (fun u : ℝ => u ^ p * Real.log u * Real.exp (-u)) (Ioi (0 : ℝ)) := by
  have hint := integrableOn_rpow_mul_exp_neg (p := p + 1) (by linarith)
  have hint0 := exp_neg_mul_integrableOn (c := 1) (by norm_num)
  refine (hint.add hint0).mono' ?_ ?_
  · have hc1 : ContinuousOn (fun u : ℝ => u ^ p) (Ioi (0 : ℝ)) :=
      ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl (ne_of_gt hx))
    have hc2 : ContinuousOn Real.log (Ioi (0 : ℝ)) :=
      continuousOn_id.log (fun x hx => ne_of_gt hx)
    exact ((hc1.mul hc2).mul (Real.continuous_exp.comp continuous_neg).continuousOn).aestronglyMeasurable
      measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    simp only [Pi.add_apply, one_mul]
    by_cases hu1 : u ≤ 1
    · have h1 := abs_rpow_mul_log_le_one hu0 hu1 hp
      have hnn : 0 ≤ u ^ (p + 1) * Real.exp (-u) := by positivity
      nlinarith [Real.exp_pos (-u)]
    · push Not at hu1
      have hlog : |Real.log u| = Real.log u := abs_of_nonneg (Real.log_nonneg hu1.le)
      have hlog_u : Real.log u ≤ u := by linarith [Real.log_le_sub_one_of_pos hu0]
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu0 p), hlog]
      have heq : u ^ p * u = u ^ (p + 1) := by
        rw [Real.rpow_add hu0, Real.rpow_one]
      have hle : u ^ p * Real.log u ≤ u ^ (p + 1) := by
        rw [← heq]; exact mul_le_mul_of_nonneg_left hlog_u (Real.rpow_pos_of_pos hu0 p).le
      nlinarith [Real.exp_pos (-u)]

lemma G_pos {p : ℝ} (hp : 0 ≤ p) : 0 < G p := by
  have hint := integrableOn_rpow_mul_exp_neg hp
  have hsub : Ioc (1 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun x hx => lt_trans zero_lt_one hx.1
  have hle1 : ∫ u in Ioc (1 : ℝ) 2, Real.exp (-2) ≤ ∫ u in Ioc (1 : ℝ) 2, u ^ p * Real.exp (-u) := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub)
      measurableSet_Ioc (fun u hu => ?_)
    have h1 : (1 : ℝ) ≤ u ^ p := Real.one_le_rpow hu.1.le hp
    have h2 : Real.exp (-2) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith [hu.2])
    nlinarith [Real.exp_pos (-2)]
  have hle2 : ∫ u in Ioc (1 : ℝ) 2, u ^ p * Real.exp (-u) ≤ G p := by
    refine setIntegral_mono_set hint ?_ (Eventually.of_forall hsub)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    exact mul_nonneg (Real.rpow_nonneg hu0.le p) (Real.exp_pos _).le
  have hval : ∫ u in Ioc (1 : ℝ) 2, Real.exp (-2) = Real.exp (-2) := by
    simp; norm_num
  linarith [Real.exp_pos (-2)]

lemma G_add_one {p : ℝ} (hp : 0 < p) : G (p + 1) = (p + 1) * G p := by
  let f : ℝ → ℝ := fun u => if u = 0 then 0 else -(u ^ (p + 1) * Real.exp (-u))
  have hcont : ContinuousWithinAt f (Ici 0) 0 := by
    rw [ContinuousWithinAt, show f 0 = 0 by simp [f]]
    refine squeeze_zero_norm' (a := fun u : ℝ => u ^ (p + 1)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with u hu
      have hu0 : 0 ≤ u := hu
      by_cases h0 : u = 0
      · subst h0; simp [f, Real.zero_rpow (by linarith : p + 1 ≠ 0)]
      · have hupos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm h0)
        simp only [f, h0, ↓reduceIte, Real.norm_eq_abs, abs_neg, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos hupos _), abs_of_pos (Real.exp_pos _)]
        have he : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        nlinarith [Real.rpow_pos_of_pos hupos (p + 1)]
    · have h := (Real.continuous_rpow_const (q := p + 1) (by linarith)).tendsto 0
      rw [Real.zero_rpow (by linarith)] at h
      exact h.mono_left nhdsWithin_le_nhds
  have hderiv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivAt f (u ^ (p + 1) * Real.exp (-u) - (p + 1) * (u ^ p * Real.exp (-u))) u := by
    intro u hu
    have hu0 : 0 < u := hu
    have hEq : f =ᶠ[𝓝 u] fun x : ℝ => -(x ^ (p + 1) * Real.exp (-x)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hu] with x hx
      have hx0 : x ≠ 0 := ne_of_gt hx
      simp [f, hx0]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hEq
    have h1 : HasDerivAt (fun x : ℝ => x ^ (p + 1)) ((p + 1) * u ^ (p + 1 - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl hu0.ne')
    rw [add_sub_cancel_right] at h1
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-u) * (-1)) u :=
      (hasDerivAt_id u).neg.exp
    have hm := (h1.mul h2).neg
    have hval : -((p + 1) * u ^ p * Real.exp (-u) + u ^ (p + 1) * (Real.exp (-u) * -1)) =
        u ^ (p + 1) * Real.exp (-u) - (p + 1) * (u ^ p * Real.exp (-u)) := by ring
    rwa [hval] at hm
  have hint1 := integrableOn_rpow_mul_exp_neg (p := p + 1) (by linarith)
  have hint2 := (integrableOn_rpow_mul_exp_neg hp.le).const_mul (p + 1)
  have htend : Tendsto f atTop (𝓝 0) := by
    set n : ℕ := Nat.ceil (p + 1)
    have hpn : p + 1 ≤ (n : ℝ) := Nat.le_ceil (p + 1)
    refine squeeze_zero_norm' (a := fun u : ℝ => u ^ n * Real.exp (-u)) ?_
      (by simpa [Real.exp_neg, div_eq_mul_inv] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have hu0 : 0 < u := by linarith
    simp only [f, ne_of_gt hu0, ↓reduceIte, Real.norm_eq_abs, abs_neg, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hu0 _), abs_of_pos (Real.exp_pos _)]
    have hle : u ^ (p + 1) ≤ u ^ n := by
      calc u ^ (p + 1) ≤ u ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le hu hpn
        _ = u ^ n := Real.rpow_natCast u n
    exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv (hint1.sub hint2) htend
  simp only [f, ↓reduceIte, sub_zero] at hftc
  rw [integral_sub hint1 hint2, integral_const_mul] at hftc
  dsimp only [G]
  linarith

/-- Elementary 3-line Young's inequality bound `G(2α) ≤ (α + 1) * (α + 2)^(α - 1) * G(α)` (NO Gamma!). -/
lemma G_two_mul_le {α : ℝ} (hα : α ∈ Ioo (1 : ℝ) 2) :
    G (2 * α) ≤ (α + 1) * (α + 2) ^ (α - 1) * G α := by
  have hα0 : 0 < α := by linarith [hα.1]
  have hα2 : 0 < α + 2 := by linarith [hα.1]
  have hw1 : 0 ≤ 2 - α := by linarith [hα.2]
  have hw2 : 0 ≤ α - 1 := by linarith [hα.1]
  have hsum : (2 - α) + (α - 1) = 1 := by ring
  have hpt : ∀ u ∈ Ioi (0 : ℝ),
      u ^ (2 * α) * Real.exp (-u) ≤
        (α + 2) ^ (α - 1) * ((2 - α) * (u ^ (α + 1) * Real.exp (-u)) +
          ((α - 1) / (α + 2)) * (u ^ (α + 2) * Real.exp (-u))) := by
    intro u hu
    have hu0 : 0 < u := hu
    have hY := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
      (Real.rpow_nonneg hu0.le (α + 1)) (div_nonneg (Real.rpow_nonneg hu0.le (α + 2)) hα2.le) hsum
    have hpow1 : (u ^ (α + 1)) ^ (2 - α) = u ^ ((α + 1) * (2 - α)) := (Real.rpow_mul hu0.le _ _).symm
    have hpow2 : (u ^ (α + 2) / (α + 2)) ^ (α - 1) =
        u ^ ((α + 2) * (α - 1)) / (α + 2) ^ (α - 1) := by
      rw [Real.div_rpow (Real.rpow_nonneg hu0.le _) hα2.le, ← Real.rpow_mul hu0.le]
    rw [hpow1, hpow2] at hY
    have hcomb : u ^ ((α + 1) * (2 - α)) * (u ^ ((α + 2) * (α - 1)) / (α + 2) ^ (α - 1)) =
        u ^ (2 * α) / (α + 2) ^ (α - 1) := by
      rw [← mul_div_assoc, ← Real.rpow_add hu0]
      congr 2; ring
    rw [hcomb] at hY
    have hpos : 0 < (α + 2) ^ (α - 1) := Real.rpow_pos_of_pos hα2 _
    have hY2 := mul_le_mul_of_nonneg_left hY hpos.le
    rw [mul_div_cancel₀ _ hpos.ne'] at hY2
    have hY3 := mul_le_mul_of_nonneg_right hY2 (Real.exp_pos (-u)).le
    calc u ^ (2 * α) * Real.exp (-u)
        ≤ (α + 2) ^ (α - 1) * ((2 - α) * u ^ (α + 1) + (α - 1) * (u ^ (α + 2) / (α + 2))) *
            Real.exp (-u) := hY3
      _ = (α + 2) ^ (α - 1) * ((2 - α) * (u ^ (α + 1) * Real.exp (-u)) +
            ((α - 1) / (α + 2)) * (u ^ (α + 2) * Real.exp (-u))) := by ring
  have hintL := integrableOn_rpow_mul_exp_neg (p := 2 * α) (by linarith)
  have hint1 := (integrableOn_rpow_mul_exp_neg (p := α + 1) (by linarith)).const_mul (2 - α)
  have hint2 := (integrableOn_rpow_mul_exp_neg (p := α + 2) (by linarith)).const_mul ((α - 1) / (α + 2))
  have hintR : IntegrableOn (fun u : ℝ =>
      (α + 2) ^ (α - 1) * ((2 - α) * (u ^ (α + 1) * Real.exp (-u)) +
        ((α - 1) / (α + 2)) * (u ^ (α + 2) * Real.exp (-u)))) (Ioi 0) :=
    (hint1.add hint2).const_mul ((α + 2) ^ (α - 1))
  have hle := setIntegral_mono_on hintL hintR measurableSet_Ioi hpt
  rw [integral_const_mul, integral_add hint1 hint2, integral_const_mul, integral_const_mul] at hle
  have hG1 : G (α + 1) = (α + 1) * G α := G_add_one hα0
  have hG2 : G (α + 2) = (α + 2) * ((α + 1) * G α) := by
    have : α + 2 = (α + 1) + 1 := by ring
    rw [this, G_add_one (by linarith), ← this, hG1]
  dsimp only [G] at hle hG1 hG2 ⊢
  rw [hG1, hG2] at hle
  have hsimp : (α + 2) ^ (α - 1) * ((2 - α) * ((α + 1) * ∫ u in Ioi (0 : ℝ), u ^ α * Real.exp (-u)) +
      (α - 1) / (α + 2) * ((α + 2) * ((α + 1) * ∫ u in Ioi (0 : ℝ), u ^ α * Real.exp (-u)))) =
      (α + 1) * (α + 2) ^ (α - 1) * ∫ u in Ioi (0 : ℝ), u ^ α * Real.exp (-u) := by
    field_simp; ring
  rwa [hsimp] at hle

/-- Elementary upper bound `∫ u^α log(u) e^{-u} ≤ log(α + 1) * G(α)`. -/
lemma integral_rpow_log_le {α : ℝ} (hα : 1 ≤ α) :
    ∫ u in Ioi (0 : ℝ), u ^ α * Real.log u * Real.exp (-u) ≤ Real.log (α + 1) * G α := by
  have hα1 : 0 < α + 1 := by linarith
  have hpt : ∀ u ∈ Ioi (0 : ℝ),
      u ^ α * Real.log u * Real.exp (-u) ≤
        (Real.log (α + 1) - 1) * (u ^ α * Real.exp (-u)) +
          (1 / (α + 1)) * (u ^ (α + 1) * Real.exp (-u)) := by
    intro u hu
    have hu0 : 0 < u := hu
    have hlog : Real.log u ≤ Real.log (α + 1) + u / (α + 1) - 1 := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hu0 hα1)
      rw [Real.log_div hu0.ne' hα1.ne'] at h1
      linarith
    have hmul := mul_le_mul_of_nonneg_left hlog (Real.rpow_pos_of_pos hu0 α).le
    have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-u)).le
    have heq : u ^ α * u = u ^ (α + 1) := by rw [Real.rpow_add hu0, Real.rpow_one]
    calc u ^ α * Real.log u * Real.exp (-u)
        ≤ u ^ α * (Real.log (α + 1) + u / (α + 1) - 1) * Real.exp (-u) := hmul2
      _ = (Real.log (α + 1) - 1) * (u ^ α * Real.exp (-u)) +
            (1 / (α + 1)) * ((u ^ α * u) * Real.exp (-u)) := by ring
      _ = (Real.log (α + 1) - 1) * (u ^ α * Real.exp (-u)) +
            (1 / (α + 1)) * (u ^ (α + 1) * Real.exp (-u)) := by rw [heq]
  have hintL := integrableOn_rpow_log_mul_exp_neg hα
  have hint1 := (integrableOn_rpow_mul_exp_neg (by linarith : 0 ≤ α)).const_mul (Real.log (α + 1) - 1)
  have hint2 := (integrableOn_rpow_mul_exp_neg (p := α + 1) (by linarith)).const_mul (1 / (α + 1))
  have hintR : IntegrableOn (fun u : ℝ =>
      (Real.log (α + 1) - 1) * (u ^ α * Real.exp (-u)) +
        (1 / (α + 1)) * (u ^ (α + 1) * Real.exp (-u))) (Ioi 0) :=
    hint1.add hint2
  have hle := setIntegral_mono_on hintL hintR measurableSet_Ioi hpt
  rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul] at hle
  have hG1 : G (α + 1) = (α + 1) * G α := G_add_one (by linarith)
  dsimp only [G] at hle hG1 ⊢
  rw [hG1] at hle
  have hsimp : (Real.log (α + 1) - 1) * (∫ u in Ioi (0 : ℝ), u ^ α * Real.exp (-u)) +
      1 / (α + 1) * ((α + 1) * ∫ u in Ioi (0 : ℝ), u ^ α * Real.exp (-u)) =
      Real.log (α + 1) * ∫ u in Ioi (0 : ℝ), u ^ α * Real.exp (-u) := by
    field_simp; ring
  rwa [hsimp] at hle

/-- Elementary upper bound on `∫ u^p |log(u / A)| e^{-u} du` (`p > 1, A > 0`). -/
lemma integral_rpow_abs_log_div_le {p A : ℝ} (hp : 1 < p) (hA : 0 < A) :
    ∫ u in Ioi (0 : ℝ), u ^ p * |Real.log (u / A)| * Real.exp (-u) ≤
      (Real.log (A / p) + (2 / 3) * (p + 1) * (p + 2) * (p + 3) / (Real.exp 1 * A ^ 3)) * G p := by
  have hp0 : 0 < p := by linarith
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hpt : ∀ u ∈ Ioi (0 : ℝ),
      u ^ p * |Real.log (u / A)| * Real.exp (-u) ≤
        (Real.log (A / p) - 1) * (u ^ p * Real.exp (-u)) +
          p * (u ^ (p - 1) * Real.exp (-u)) +
          ((2 / 3 : ℝ) / (Real.exp 1 * A ^ 3)) * (u ^ (p + 3) * Real.exp (-u)) := by
    intro u hu
    have hu0 : 0 < u := hu
    have hstep1 : |Real.log (u / A)| ≤ Real.log A - Real.log u + (2 / 3) * u ^ 3 / (Real.exp 1 * A ^ 3) := by
      by_cases huA : u ≤ A
      · have hle1 : u / A ≤ 1 := (div_le_one hA).mpr huA
        rw [abs_of_nonpos (Real.log_nonpos (div_pos hu0 hA).le hle1), Real.log_div hu0.ne' hA.ne']
        have hnn : 0 ≤ (2 / 3) * u ^ 3 / (Real.exp 1 * A ^ 3) := by positivity
        linarith
      · push Not at huA
        have hgt1 : 1 ≤ u / A := (one_le_div hA).mpr huA.le
        rw [abs_of_nonneg (Real.log_nonneg hgt1)]
        have hlog3 : 2 * Real.log (u / A) ≤ (2 / 3) * u ^ 3 / (Real.exp 1 * A ^ 3) := by
          have hy : 0 < (u / A) ^ 3 / Real.exp 1 := by positivity
          have hl := Real.log_le_sub_one_of_pos hy
          rw [Real.log_div (by positivity) he_pos.ne', Real.log_pow, Real.log_exp] at hl
          have hpow : (u / A) ^ 3 / Real.exp 1 = u ^ 3 / (Real.exp 1 * A ^ 3) := by
            rw [div_pow]; field_simp
          rw [hpow] at hl
          push_cast at hl
          have hmul23 : (2 / 3 : ℝ) * (u ^ 3 / (Real.exp 1 * A ^ 3)) =
              (2 / 3) * u ^ 3 / (Real.exp 1 * A ^ 3) := by ring
          linarith
        rw [Real.log_div hu0.ne' hA.ne'] at hlog3 ⊢
        linarith
    have hstep2 : -Real.log u ≤ p / u - 1 - Real.log p := by
      have hl := Real.log_le_sub_one_of_pos (div_pos hp0 hu0)
      rw [Real.log_div hp0.ne' hu0.ne'] at hl
      linarith
    have hcomb : |Real.log (u / A)| ≤
        Real.log (A / p) - 1 + p / u + (2 / 3) * u ^ 3 / (Real.exp 1 * A ^ 3) := by
      rw [Real.log_div hA.ne' hp0.ne']
      linarith
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcomb (Real.rpow_pos_of_pos hu0 p).le)
      (Real.exp_pos (-u)).le
    have hup1 : u ^ p / u = u ^ (p - 1) := by
      rw [Real.rpow_sub hu0, Real.rpow_one]
    have hup3 : u ^ p * u ^ 3 = u ^ (p + 3) := by
      rw [Real.rpow_add hu0, show u ^ (3 : ℝ) = u ^ (3 : ℕ) by exact Real.rpow_natCast u 3]
    calc u ^ p * |Real.log (u / A)| * Real.exp (-u)
        ≤ u ^ p * (Real.log (A / p) - 1 + p / u + (2 / 3) * u ^ 3 / (Real.exp 1 * A ^ 3)) *
            Real.exp (-u) := hmul
      _ = (Real.log (A / p) - 1) * (u ^ p * Real.exp (-u)) +
            p * ((u ^ p / u) * Real.exp (-u)) +
            ((2 / 3 : ℝ) / (Real.exp 1 * A ^ 3)) * ((u ^ p * u ^ 3) * Real.exp (-u)) := by ring
      _ = (Real.log (A / p) - 1) * (u ^ p * Real.exp (-u)) +
            p * (u ^ (p - 1) * Real.exp (-u)) +
            ((2 / 3 : ℝ) / (Real.exp 1 * A ^ 3)) * (u ^ (p + 3) * Real.exp (-u)) := by
          rw [hup1, hup3]
  have hintL : IntegrableOn (fun u : ℝ => u ^ p * |Real.log (u / A)| * Real.exp (-u)) (Ioi 0) := by
    have h1 := (integrableOn_rpow_log_mul_exp_neg hp.le).abs
    have h2 := (integrableOn_rpow_mul_exp_neg hp0.le).const_mul |Real.log A|
    refine (h1.add h2).mono' ?_ ?_
    · have hc1 : ContinuousOn (fun u : ℝ => u ^ p) (Ioi 0) :=
        ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl (ne_of_gt hx))
      have hc2 : ContinuousOn (fun u : ℝ => |Real.log (u / A)|) (Ioi 0) :=
        (continuousOn_id.div_const A |>.log (fun x hx => (div_pos hx hA).ne')).abs
      exact ((hc1.mul hc2).mul (Real.continuous_exp.comp continuous_neg).continuousOn).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      simp only [Pi.add_apply]
      rw [Real.log_div hu0.ne' hA.ne']
      have htri : |Real.log u - Real.log A| ≤ |Real.log u| + |Real.log A| := abs_sub _ _
      have habs : |u ^ p * Real.log u * Real.exp (-u)| = u ^ p * |Real.log u| * Real.exp (-u) := by
        rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu0 p), abs_of_pos (Real.exp_pos _)]
      rw [habs]
      have hnn : 0 ≤ u ^ p * Real.exp (-u) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htri (Real.rpow_pos_of_pos hu0 p).le)
        (Real.exp_pos (-u)).le]
  have hint1 := (integrableOn_rpow_mul_exp_neg hp0.le).const_mul (Real.log (A / p) - 1)
  have hint2 := (integrableOn_rpow_mul_exp_neg (p := p - 1) (by linarith)).const_mul p
  have hint3 := (integrableOn_rpow_mul_exp_neg (p := p + 3) (by linarith)).const_mul
    ((2 / 3 : ℝ) / (Real.exp 1 * A ^ 3))
  have hint12 : IntegrableOn (fun u : ℝ =>
      (Real.log (A / p) - 1) * (u ^ p * Real.exp (-u)) +
        p * (u ^ (p - 1) * Real.exp (-u))) (Ioi 0) := hint1.add hint2
  have hintR : IntegrableOn (fun u : ℝ =>
      ((Real.log (A / p) - 1) * (u ^ p * Real.exp (-u)) +
        p * (u ^ (p - 1) * Real.exp (-u))) +
        ((2 / 3 : ℝ) / (Real.exp 1 * A ^ 3)) * (u ^ (p + 3) * Real.exp (-u))) (Ioi 0) :=
    hint12.add hint3
  have hle := setIntegral_mono_on hintL hintR measurableSet_Ioi hpt
  rw [integral_add hint12 hint3, integral_add hint1 hint2,
    integral_const_mul, integral_const_mul, integral_const_mul] at hle
  have hGm1 : p * G (p - 1) = G p := by
    have h := G_add_one (p := p - 1) (by linarith)
    have heq : (p - 1) + 1 = p := by ring
    rw [heq] at h
    exact h.symm
  have hGp3 : G (p + 3) = (p + 1) * (p + 2) * (p + 3) * G p := by
    have h1 := G_add_one hp0
    have h2 := G_add_one (p := p + 1) (by linarith)
    have h3 := G_add_one (p := p + 2) (by linarith)
    have e2 : (p + 1) + 1 = p + 2 := by ring
    have e3 : (p + 2) + 1 = p + 3 := by ring
    rw [e2] at h2; rw [e3] at h3
    rw [h3, h2, h1]; ring
  dsimp only [G] at hle hGm1 hGp3 ⊢
  rw [hGm1, hGp3] at hle
  have hsimp : (Real.log (A / p) - 1) * (∫ u in Ioi (0 : ℝ), u ^ p * Real.exp (-u)) +
      (∫ u in Ioi (0 : ℝ), u ^ p * Real.exp (-u)) +
      (2 / 3 : ℝ) / (Real.exp 1 * A ^ 3) *
        ((p + 1) * (p + 2) * (p + 3) * ∫ u in Ioi (0 : ℝ), u ^ p * Real.exp (-u)) =
      (Real.log (A / p) + (2 / 3) * (p + 1) * (p + 2) * (p + 3) / (Real.exp 1 * A ^ 3)) *
        ∫ u in Ioi (0 : ℝ), u ^ p * Real.exp (-u) := by
    ring
  rwa [hsimp] at hle

/-- Complex exponential remainder bounds `‖e^{-iy} - 1‖ ≤ y` and `‖e^{-iy} - 1 + iy‖ ≤ y^2 / 2` (`y ≥ 0`). -/
lemma norm_cexp_neg_I_sub_one {y : ℝ} (hy : 0 ≤ y) :
    ‖Complex.exp (-(Complex.I * (y : ℂ))) - 1‖ ≤ y := by
  have h1 : Complex.exp (-(Complex.I * (y : ℂ))) - 1 =
      (((Real.cos y - 1 : ℝ) : ℂ) + ((-Real.sin y : ℝ) : ℂ) * Complex.I) := by
    have he : -(Complex.I * (y : ℂ)) = ((-y : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [he, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [h1]
  have hsq : ‖((Real.cos y - 1 : ℝ) : ℂ) + ((-Real.sin y : ℝ) : ℂ) * Complex.I‖ ^ 2 ≤ y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
      add_zero, mul_one, zero_add]
    have htrig : (Real.cos y - 1) * (Real.cos y - 1) + (-Real.sin y) * (-Real.sin y) =
        4 * (Real.sin (y / 2)) ^ 2 := by
      have hc : Real.cos y = 1 - 2 * (Real.sin (y / 2)) ^ 2 := by
        have h := Real.cos_two_mul' (y / 2)
        have h2 : 2 * (y / 2) = y := by ring
        rw [h2] at h
        have hsc := Real.sin_sq_add_cos_sq (y / 2)
        linarith
      have hsc2 := Real.sin_sq_add_cos_sq y
      nlinarith
    rw [htrig]
    have hsin : |Real.sin (y / 2)| ≤ y / 2 := by
      have h := Real.abs_sin_le_abs (x := y / 2)
      rwa [abs_of_nonneg (by linarith : 0 ≤ y / 2)] at h
    have hsin2 : (Real.sin (y / 2)) ^ 2 ≤ (y / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (y / 2))]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    linarith
  nlinarith [norm_nonneg (((Real.cos y - 1 : ℝ) : ℂ) + ((-Real.sin y : ℝ) : ℂ) * Complex.I)]

lemma norm_cexp_neg_I_sub_one_add {y : ℝ} (hy : 0 ≤ y) :
    ‖Complex.exp (-(Complex.I * (y : ℂ))) - 1 + Complex.I * (y : ℂ)‖ ≤ y ^ 2 / 2 := by
  let g : ℝ → ℂ := fun s => Complex.exp (-(Complex.I * (s : ℂ))) - 1 + Complex.I * (s : ℂ)
  let g' : ℝ → ℂ := fun s => (-Complex.I) * (Complex.exp (-(Complex.I * (s : ℂ))) - 1)
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) y, HasDerivAt g (g' s) s := by
    intro s _
    have hI : HasDerivAt (fun u : ℝ => -(Complex.I * (u : ℂ))) (-Complex.I) s := by
      have h1 : HasDerivAt (fun u : ℝ => (-Complex.I) * (u : ℂ)) ((-Complex.I) * 1) s :=
        Complex.ofRealCLM.hasDerivAt.const_mul (-Complex.I)
      simpa [neg_mul] using h1
    have hexp : HasDerivAt (fun u : ℝ => Complex.exp (-(Complex.I * (u : ℂ))))
        ((-Complex.I) * Complex.exp (-(Complex.I * (s : ℂ)))) s := by
      have h := ((Complex.hasDerivAt_exp (-(Complex.I * (s : ℂ)))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hI
      simpa [Function.comp_def, mul_comm] using h
    have hlin : HasDerivAt (fun u : ℝ => Complex.I * (u : ℂ)) Complex.I s := by
      simpa using Complex.ofRealCLM.hasDerivAt.const_mul Complex.I
    have hall := (hexp.sub_const 1).add hlin
    have hval : (-Complex.I) * Complex.exp (-(Complex.I * (s : ℂ))) + Complex.I = g' s := by
      dsimp only [g']; ring
    rwa [hval] at hall
  have hint : IntervalIntegrable g' volume 0 y := by
    have hc : Continuous g' := by dsimp only [g']; fun_prop
    exact hc.intervalIntegrable 0 y
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero] at hftc
  change ‖g y‖ ≤ y ^ 2 / 2
  rw [← hftc]
  have hle : ‖∫ s in (0 : ℝ)..y, g' s‖ ≤ ∫ s in (0 : ℝ)..y, s := by
    refine intervalIntegral.norm_integral_le_of_norm_le hy ?_ (continuous_id.intervalIntegrable 0 y)
    refine Eventually.of_forall fun s hs => ?_
    dsimp only [g']
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    exact norm_cexp_neg_I_sub_one hs.1.le
  have hval : ∫ s in (0 : ℝ)..y, s = y ^ 2 / 2 := by
    simp [integral_id]
  linarith

/-- Substitution `r = u / A` on `Ioi 0` (`A > 0`). -/
lemma integral_Ioi_comp_div {A : ℝ} (hA : 0 < A) (f : ℝ → ℝ) :
    ∫ r in Ioi (0 : ℝ), f r = A⁻¹ * ∫ u in Ioi (0 : ℝ), f (u / A) := by
  have himg : (fun u : ℝ => u / A) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext r; constructor
    · rintro ⟨u, hu, rfl⟩; exact div_pos hu hA
    · intro hr; exact ⟨r * A, mul_pos hr hA, mul_div_cancel_right₀ r hA.ne'⟩
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun u : ℝ => u / A) A⁻¹ (Ioi 0) x := by
    intro x _
    have h := ((hasDerivAt_id x).div_const A).hasDerivWithinAt (s := Ioi 0)
    simpa [one_div] using h
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv
    (fun x _ y _ hxy => by
      have := congrArg (· * A) hxy
      simpa [div_mul_cancel₀ _ hA.ne'] using this) f
  rw [himg] at hsub
  rw [hsub]
  simp only [abs_of_pos (inv_pos.mpr hA), smul_eq_mul, integral_const_mul]

/-- 3-line derivative-free bound `(C + α log t) / t^α ≤ (C + α log 10) / 10^α` (`t ≥ 10, α ≥ 1`). -/
lemma add_log_div_rpow_le {C α t : ℝ} (ht : 10 ≤ t) (hα : 1 ≤ α) (hC : 1 ≤ C + α * Real.log 10) :
    t ^ (-α) * (C + α * Real.log t) ≤ (10 : ℝ) ^ (-α) * (C + α * Real.log 10) := by
  have ht0 : 0 < t := by linarith
  have hy1 : 1 ≤ t / 10 := by linarith
  have hy0 : 0 < t / 10 := by linarith
  have hya1 : 1 ≤ (t / 10) ^ α := Real.one_le_rpow hy1 (by linarith)
  have hlog_y : α * Real.log (t / 10) ≤ (t / 10) ^ α - 1 := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy0 α)
    rwa [Real.log_rpow hy0] at h1
  have hmul : C + α * Real.log t ≤ (C + α * Real.log 10) * (t / 10) ^ α := by
    have hsplit : Real.log t = Real.log 10 + Real.log (t / 10) := by
      rw [Real.log_div ht0.ne' (by norm_num : (10 : ℝ) ≠ 0)]; ring
    rw [hsplit]
    nlinarith
  have htpow : t ^ (-α) * (t / 10) ^ α = (10 : ℝ) ^ (-α) := by
    rw [Real.div_rpow ht0.le (by norm_num : (0 : ℝ) ≤ 10), Real.rpow_neg ht0.le,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 10)]
    have h1 : t ^ α ≠ 0 := (Real.rpow_pos_of_pos ht0 α).ne'
    field_simp
  calc t ^ (-α) * (C + α * Real.log t)
      ≤ t ^ (-α) * ((C + α * Real.log 10) * (t / 10) ^ α) :=
        mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg ht0.le _)
    _ = (t ^ (-α) * (t / 10) ^ α) * (C + α * Real.log 10) := by ring
    _ = (10 : ℝ) ^ (-α) * (C + α * Real.log 10) := by rw [htpow]

/-- Tail lower bound on the linearized leading term `Lead`. -/
lemma tail_Lead_lb {t α a₀ a₁ : ℝ}
    (ht : 10 ≤ t) (hα : α ∈ Ioo (1 : ℝ) 2)
    (ha₀ : 1 ≤ a₀) (ha₁ : a₁ ≤ 2) (hα0 : a₀ ≤ α) (hα1 : α ≤ a₁) :
    t ^ (-(α + 1)) * G α *
      (Real.sin (a₁ * Real.pi / 2) * (a₀ * Real.log (10 / (a₁ + 1)) + 1) +
        (-Real.cos (a₀ * Real.pi / 2)) * (a₀ * Real.pi / 2)) ≤
    (∫ r in Ioi (0 : ℝ),
      ΨLin t α ((Real.log r : ℂ) + Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ))).re := by
  have ht0 : 0 < t := by linarith
  have hα0_pos : 0 < α := by linarith [hα.1]
  have hint_pi2 : IntegrableOn
      (fun r : ℝ => ΨLin t α ((Real.log r : ℂ) + Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) (Ioi 0) := by
    have hc : 0 < t / 4 := by positivity
    set C : ℝ := 1 * (300 * (1 + t) * (1 + (6 / (t / 4)) ^ 6))
    refine (const_mul_exp_neg_integrableOn hc C).mono' ?_ ?_
    · have hcL : ContinuousOn (fun r : ℝ => (Real.log r : ℂ) + Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) (Ioi 0) :=
        (Complex.continuous_ofReal.continuousOn.comp (continuousOn_id.log (fun x hx => ne_of_gt hx))
          (mapsTo_univ _ _)).add continuousOn_const
      have hcΨ : Continuous (ΨLin t α) := by unfold ΨLin; fun_prop
      exact ((hcΨ.continuousOn.comp hcL (mapsTo_univ _ _)).mul continuousOn_const).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 < r := hr
      rw [norm_mul, show ‖Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ))‖ = 1 by
        rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _, mul_one]
      have hE : ‖Complex.exp (Complex.I * (t : ℂ) *
          Complex.exp ((Real.log r : ℂ) + Complex.I * ((Real.pi / 2 : ℝ) : ℂ)))‖ ≤
          1 * Real.exp (-(2 * (t / 4) * r)) := by
        rw [one_mul, Complex.norm_exp, re_I_mul_t_mul_cexp_L hr0, Real.sin_pi_div_two, mul_one]
        apply Real.exp_le_exp.mpr; nlinarith [mul_pos ht0 hr0]
      exact (ΨLin_bounds hc hr0 hα.1.le hα.2.le
        (by rw [abs_of_pos (by positivity)]; linarith [Real.pi_pos]) ht0.le (by norm_num) hE).1
  have hre_pt : ∀ r ∈ Ioi (0 : ℝ),
      (ΨLin t α ((Real.log r : ℂ) + Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ))).re =
      r ^ α * (Real.sin (α * Real.pi / 2) * (1 - α * Real.log r) +
        (-Real.cos (α * Real.pi / 2)) * (α * Real.pi / 2)) * Real.exp (-(t * r)) := by
    intro r hr
    have hr0 : 0 < r := hr
    have hexpI : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
      rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    have hW : Complex.exp ((α : ℂ) * ((Real.log r : ℂ) + Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) =
        ((r ^ α : ℝ) : ℂ) * (((Real.cos (α * Real.pi / 2) : ℝ) : ℂ) +
          ((Real.sin (α * Real.pi / 2) : ℝ) : ℂ) * Complex.I) := by
      rw [cexp_mul_L_eq hr0, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
      have : α * (Real.pi / 2) = α * Real.pi / 2 := by ring
      rw [this]
    have hE : Complex.exp (Complex.I * (t : ℂ) *
        Complex.exp ((Real.log r : ℂ) + Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) =
        ((Real.exp (-(t * r)) : ℝ) : ℂ) := by
      rw [cexp_L_eq hr0, hexpI, Complex.ofReal_exp]
      congr 1; push_cast; ring_nf; simp [Complex.I_sq]
    dsimp only [ΨLin]
    rw [hexpI, hW, hE]
    simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
      Complex.mul_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hLead_eq :
      (∫ r in Ioi (0 : ℝ),
        ΨLin t α ((Real.log r : ℂ) + Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ))).re =
      ∫ r in Ioi (0 : ℝ),
        r ^ α * (Real.sin (α * Real.pi / 2) * (1 - α * Real.log r) +
          (-Real.cos (α * Real.pi / 2)) * (α * Real.pi / 2)) * Real.exp (-(t * r)) := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_pi2]
    simp only [Complex.reCLM_apply]
    exact setIntegral_congr_fun measurableSet_Ioi hre_pt
  rw [hLead_eq, integral_Ioi_comp_div ht0]
  have hsub_eq : ∀ u ∈ Ioi (0 : ℝ),
      (u / t) ^ α * (Real.sin (α * Real.pi / 2) * (1 - α * Real.log (u / t)) +
        (-Real.cos (α * Real.pi / 2)) * (α * Real.pi / 2)) * Real.exp (-(t * (u / t))) =
      t ^ (-α) * ((Real.sin (α * Real.pi / 2) * (1 + α * Real.log t) +
        (-Real.cos (α * Real.pi / 2)) * (α * Real.pi / 2)) * (u ^ α * Real.exp (-u)) -
        (Real.sin (α * Real.pi / 2) * α) * (u ^ α * Real.log u * Real.exp (-u))) := by
    intro u hu
    have hu0 : 0 < u := hu
    rw [Real.div_rpow hu0.le ht0.le, Real.log_div hu0.ne' ht0.ne',
      mul_div_cancel₀ u ht0.ne', Real.rpow_neg ht0.le]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hsub_eq, integral_const_mul]
  have hintG := (integrableOn_rpow_mul_exp_neg hα0_pos.le).const_mul
    (Real.sin (α * Real.pi / 2) * (1 + α * Real.log t) + (-Real.cos (α * Real.pi / 2)) * (α * Real.pi / 2))
  have hintL := (integrableOn_rpow_log_mul_exp_neg hα.1.le).const_mul (Real.sin (α * Real.pi / 2) * α)
  rw [integral_sub hintG hintL, integral_const_mul, integral_const_mul]
  have hsin_pos : 0 ≤ Real.sin (α * Real.pi / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hα.1, Real.pi_pos]) (by nlinarith [hα.2, Real.pi_pos])
  have hlog_ub := integral_rpow_log_le hα.1.le
  have ht_pow : t⁻¹ * t ^ (-α) = t ^ (-(α + 1)) := by
    rw [← Real.rpow_neg_one t, ← Real.rpow_add ht0]; congr 1; ring
  have hG_pos : 0 < G α := G_pos hα0_pos.le
  have hstepA : t ^ (-(α + 1)) * G α *
      (Real.sin (α * Real.pi / 2) * (α * Real.log (t / (α + 1)) + 1) +
        (-Real.cos (α * Real.pi / 2)) * (α * Real.pi / 2)) ≤
      t⁻¹ * (t ^ (-α) * ((Real.sin (α * Real.pi / 2) * (1 + α * Real.log t) +
        (-Real.cos (α * Real.pi / 2)) * (α * Real.pi / 2)) * G α -
        Real.sin (α * Real.pi / 2) * α * ∫ u in Ioi (0 : ℝ), u ^ α * Real.log u * Real.exp (-u))) := by
    rw [← mul_assoc, ht_pow, Real.log_div ht0.ne' (by linarith : α + 1 ≠ 0)]
    have h1 : Real.sin (α * Real.pi / 2) * α * ∫ u in Ioi (0 : ℝ), u ^ α * Real.log u * Real.exp (-u) ≤
        Real.sin (α * Real.pi / 2) * α * (Real.log (α + 1) * G α) :=
      mul_le_mul_of_nonneg_left hlog_ub (by positivity)
    have h2 : G α * (Real.sin (α * Real.pi / 2) * (α * (Real.log t - Real.log (α + 1)) + 1) +
        (-Real.cos (α * Real.pi / 2)) * (α * Real.pi / 2)) ≤
        (Real.sin (α * Real.pi / 2) * (1 + α * Real.log t) +
          (-Real.cos (α * Real.pi / 2)) * (α * Real.pi / 2)) * G α -
        Real.sin (α * Real.pi / 2) * α * ∫ u in Ioi (0 : ℝ), u ^ α * Real.log u * Real.exp (-u) := by
      linarith
    calc t ^ (-(α + 1)) * G α *
          (Real.sin (α * Real.pi / 2) * (α * (Real.log t - Real.log (α + 1)) + 1) +
            (-Real.cos (α * Real.pi / 2)) * (α * Real.pi / 2))
        = t ^ (-(α + 1)) * (G α * (Real.sin (α * Real.pi / 2) * (α * (Real.log t - Real.log (α + 1)) + 1) +
            (-Real.cos (α * Real.pi / 2)) * (α * Real.pi / 2))) := by ring
      _ ≤ t ^ (-(α + 1)) * ((Real.sin (α * Real.pi / 2) * (1 + α * Real.log t) +
            (-Real.cos (α * Real.pi / 2)) * (α * Real.pi / 2)) * G α -
          Real.sin (α * Real.pi / 2) * α * ∫ u in Ioi (0 : ℝ), u ^ α * Real.log u * Real.exp (-u)) :=
        mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg ht0.le _)
  have hsin_mono : Real.sin (a₁ * Real.pi / 2) ≤ Real.sin (α * Real.pi / 2) := by
    have h1 : Real.sin (a₁ * Real.pi / 2) = Real.sin (Real.pi - a₁ * Real.pi / 2) := (Real.sin_pi_sub _).symm
    have h2 : Real.sin (α * Real.pi / 2) = Real.sin (Real.pi - α * Real.pi / 2) := (Real.sin_pi_sub _).symm
    rw [h1, h2]
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by nlinarith [ha₁, Real.pi_pos], by nlinarith [ha₀, hα0, hα1, Real.pi_pos]⟩
      ⟨by nlinarith [hα.2, Real.pi_pos], by nlinarith [hα.1, Real.pi_pos]⟩
      (by nlinarith [hα1, Real.pi_pos])
  have hncos_mono : -Real.cos (a₀ * Real.pi / 2) ≤ -Real.cos (α * Real.pi / 2) := by
    have h : Real.cos (α * Real.pi / 2) ≤ Real.cos (a₀ * Real.pi / 2) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨by nlinarith [ha₀, Real.pi_pos], by nlinarith [ha₀, hα0, hα.2, Real.pi_pos]⟩
        ⟨by nlinarith [hα.1, Real.pi_pos], by nlinarith [hα.2, Real.pi_pos]⟩
        (by nlinarith [hα0, Real.pi_pos])
    linarith
  have hncos_a0_nn : 0 ≤ -Real.cos (a₀ * Real.pi / 2) := by
    have h : Real.cos (a₀ * Real.pi / 2) ≤ Real.cos (Real.pi / 2) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by nlinarith [ha₀, Real.pi_pos], by nlinarith [ha₀, hα0, hα.2, Real.pi_pos]⟩
        (by nlinarith [ha₀, Real.pi_pos])
    rw [Real.cos_pi_div_two] at h; linarith
  have hlog_mono : Real.log (10 / (a₁ + 1)) ≤ Real.log (t / (α + 1)) := by
    apply Real.log_le_log (div_pos (by norm_num) (by linarith))
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hlog_nn : 0 ≤ Real.log (10 / (a₁ + 1)) :=
    Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))
  have hbr_le :
      Real.sin (a₁ * Real.pi / 2) * (a₀ * Real.log (10 / (a₁ + 1)) + 1) +
        (-Real.cos (a₀ * Real.pi / 2)) * (a₀ * Real.pi / 2) ≤
      Real.sin (α * Real.pi / 2) * (α * Real.log (t / (α + 1)) + 1) +
        (-Real.cos (α * Real.pi / 2)) * (α * Real.pi / 2) := by
    have h1 : a₀ * Real.log (10 / (a₁ + 1)) + 1 ≤ α * Real.log (t / (α + 1)) + 1 := by
      have hm := mul_le_mul hα0 hlog_mono hlog_nn (by linarith : 0 ≤ α)
      linarith
    have h2 : Real.sin (a₁ * Real.pi / 2) * (a₀ * Real.log (10 / (a₁ + 1)) + 1) ≤
        Real.sin (α * Real.pi / 2) * (α * Real.log (t / (α + 1)) + 1) :=
      mul_le_mul hsin_mono h1 (by linarith [mul_nonneg (by linarith : 0 ≤ a₀) hlog_nn]) hsin_pos
    have h3 : (-Real.cos (a₀ * Real.pi / 2)) * (a₀ * Real.pi / 2) ≤
        (-Real.cos (α * Real.pi / 2)) * (α * Real.pi / 2) :=
      mul_le_mul hncos_mono (by nlinarith [Real.pi_pos])
        (by nlinarith [ha₀, Real.pi_pos]) (by linarith)
    linarith
  have hpref_nn : 0 ≤ t ^ (-(α + 1)) * G α := mul_nonneg (Real.rpow_nonneg ht0.le _) hG_pos.le
  exact le_trans (mul_le_mul_of_nonneg_left hbr_le hpref_nn) hstepA

/-- Part 1 of tail remainder upper bound: reduction to `G(2α)` moment along `θ = π / (2 α)`. -/
lemma tail_Rem_step1 {t α : ℝ} (ht : 10 ≤ t) (hα : α ∈ Ioo (1 : ℝ) 2) :
    let θ := Real.pi / (2 * α)
    let A := t * Real.sin θ
    |(∫ r in Ioi (0 : ℝ),
        (ΨRay t α ((Real.log r : ℂ) + Complex.I * (θ : ℂ)) -
          ΨLin t α ((Real.log r : ℂ) + Complex.I * (θ : ℂ))) *
          Complex.exp (Complex.I * (θ : ℂ))).re| ≤
    A ^ (-(2 * α + 1)) * G (2 * α) *
      (1 / 2 + α * (Real.log (A / (2 * α)) +
        (2 / 3) * (2 * α + 1) * (2 * α + 2) * (2 * α + 3) / (Real.exp 1 * A ^ 3) + θ)) := by
  intro θ A
  have ht0 : 0 < t := by linarith
  have hα0_pos : 0 < α := by linarith [hα.1]
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hθ_lo : Real.pi / 6 ≤ θ := by
    dsimp only [θ]; rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith [hα.2, Real.pi_pos]
  have hθ_hi : θ ≤ Real.pi / 2 := by
    dsimp only [θ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [hα.1, Real.pi_pos]
  have hs_lo : (1 / 2 : ℝ) ≤ Real.sin θ := by
    rw [← Real.sin_pi_div_six]
    exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [hθ_lo, Real.pi_pos], hθ_hi⟩ hθ_lo
  have hs_pos : 0 < Real.sin θ := by linarith
  have hA_pos : 0 < A := mul_pos ht0 hs_pos
  have hpt_rem : ∀ r ∈ Ioi (0 : ℝ),
      ‖(ΨRay t α ((Real.log r : ℂ) + Complex.I * (θ : ℂ)) -
        ΨLin t α ((Real.log r : ℂ) + Complex.I * (θ : ℂ))) *
        Complex.exp (Complex.I * (θ : ℂ))‖ ≤
      (r ^ (2 * α) / 2 + α * r ^ (2 * α) * (|Real.log r| + θ)) * Real.exp (-(A * r)) := by
    intro r hr
    have hr0 : 0 < r := hr
    rw [norm_mul, show ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _, mul_one]
    set L : ℂ := (Real.log r : ℂ) + Complex.I * (θ : ℂ)
    set W : ℂ := Complex.exp ((α : ℂ) * L)
    set Z : ℂ := Complex.I * (t : ℂ) * Complex.exp L
    have hW_eq : W = Complex.I * ((r ^ α : ℝ) : ℂ) := by
      dsimp only [W, L]
      rw [cexp_mul_L_eq hr0]
      have hαθ : α * θ = Real.pi / 2 := by dsimp only [θ]; field_simp
      rw [hαθ, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp [mul_comm]
    have hdiff : ΨRay t α L - ΨLin t α L =
        ((Complex.exp (-W) - 1 + W) + (α : ℂ) * W * L * (Complex.exp (-W) - 1)) * Complex.exp Z := by
      dsimp only [ΨRay, ΨLin]; rw [Complex.exp_add]; ring
    rw [hdiff, norm_mul]
    have hEZ : ‖Complex.exp Z‖ = Real.exp (-(A * r)) := by
      dsimp only [Z, L, A]
      rw [Complex.norm_exp, re_I_mul_t_mul_cexp_L hr0]; congr 1; ring
    rw [hEZ]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    have h1 : ‖Complex.exp (-W) - 1 + W‖ ≤ (r ^ α) ^ 2 / 2 := by
      rw [hW_eq]
      exact norm_cexp_neg_I_sub_one_add (Real.rpow_pos_of_pos hr0 α).le
    have h2 : ‖Complex.exp (-W) - 1‖ ≤ r ^ α := by
      rw [hW_eq]
      exact norm_cexp_neg_I_sub_one (Real.rpow_pos_of_pos hr0 α).le
    have hW_n : ‖W‖ = r ^ α := norm_cexp_mul_L hr0
    have hL_n : ‖L‖ ≤ |Real.log r| + θ := by
      dsimp only [L]
      have h := norm_add_le (Real.log r : ℂ) (Complex.I * (θ : ℂ))
      rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hθ_pos] at h
      exact h
    have hra2 : (r ^ α) ^ 2 = r ^ (2 * α) := by
      rw [← Real.rpow_natCast (r ^ α) 2, ← Real.rpow_mul hr0.le]; congr 1; ring
    have hα_n : ‖(α : ℂ)‖ = α := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα0_pos]
    have hterm2 : ‖(α : ℂ) * W * L * (Complex.exp (-W) - 1)‖ ≤
        α * r ^ (2 * α) * (|Real.log r| + θ) := by
      rw [norm_mul, norm_mul, norm_mul, hα_n, hW_n]
      have hstep1 := mul_le_mul_of_nonneg_left hL_n (show 0 ≤ α * r ^ α by positivity)
      have hstep := mul_le_mul hstep1 h2 (norm_nonneg _) (by positivity)
      calc α * r ^ α * ‖L‖ * ‖Complex.exp (-W) - 1‖
          ≤ α * r ^ α * (|Real.log r| + θ) * r ^ α := hstep
        _ = α * (r ^ α) ^ 2 * (|Real.log r| + θ) := by ring
        _ = α * r ^ (2 * α) * (|Real.log r| + θ) := by rw [hra2]
    calc ‖(Complex.exp (-W) - 1 + W) + (α : ℂ) * W * L * (Complex.exp (-W) - 1)‖
        ≤ ‖Complex.exp (-W) - 1 + W‖ + ‖(α : ℂ) * W * L * (Complex.exp (-W) - 1)‖ :=
          norm_add_le _ _
      _ ≤ r ^ (2 * α) / 2 + α * r ^ (2 * α) * (|Real.log r| + θ) := by rw [hra2] at h1; linarith
  have hint_ub_r : IntegrableOn
      (fun r : ℝ => (r ^ (2 * α) / 2 + α * r ^ (2 * α) * (|Real.log r| + θ)) * Real.exp (-(A * r)))
      (Ioi 0) := by
    have hdom := const_mul_exp_neg_integrableOn (c := A / 2) (by positivity)
      (100 * (1 + (5 / (A / 2)) ^ 5))
    refine hdom.mono' ?_ ?_
    · have hc1 : ContinuousOn (fun r : ℝ => r ^ (2 * α)) (Ioi 0) :=
        ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl (ne_of_gt hx))
      have hc2 : ContinuousOn (fun r : ℝ => |Real.log r|) (Ioi 0) :=
        (continuousOn_id.log (fun x hx => ne_of_gt hx)).abs
      exact (((hc1.div_const 2).add ((continuousOn_const.mul hc1).mul (hc2.add continuousOn_const))).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 < r := hr
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hsplit : Real.exp (-(A * r)) = Real.exp (-((A / 2) * r)) * Real.exp (-((A / 2) * r)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsplit, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      have hθ_lt : θ ≤ 2 := by linarith [hθ_hi, Real.pi_lt_four]
      have hpoly : r ^ (2 * α) / 2 + α * r ^ (2 * α) * (|Real.log r| + θ) ≤ 20 * (1 + r ^ (5 : ℕ)) := by
        have hdist : r ^ (2 * α) / 2 + α * r ^ (2 * α) * (|Real.log r| + θ) =
            r ^ (2 * α) / 2 + α * (r ^ (2 * α) * |Real.log r|) + α * (r ^ (2 * α) * θ) := by ring
        rw [hdist]
        by_cases hr1 : r ≤ 1
        · have h1 := abs_rpow_mul_log_le_one hr0 hr1 (by linarith [hα.1] : 1 ≤ 2 * α)
          rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr0 _)] at h1
          have h2 : r ^ (2 * α) ≤ 1 := Real.rpow_le_one hr0.le hr1 (by linarith)
          have h2θ : r ^ (2 * α) * θ ≤ 2 := by nlinarith [Real.rpow_pos_of_pos hr0 (2 * α)]
          have h5 : 0 ≤ r ^ (5 : ℕ) := by positivity
          nlinarith [hα.2, hα0_pos, Real.rpow_pos_of_pos hr0 (2 * α)]
        · push Not at hr1
          have hlog : |Real.log r| = Real.log r := abs_of_nonneg (Real.log_nonneg hr1.le)
          have hlogr : Real.log r ≤ r := by linarith [Real.log_le_sub_one_of_pos hr0]
          have hra : r ^ (2 * α) ≤ r ^ (4 : ℕ) := by
            calc r ^ (2 * α) ≤ r ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1.le (by linarith [hα.2])
              _ = r ^ (4 : ℕ) := Real.rpow_natCast r 4
          have hr45 : r ^ (4 : ℕ) ≤ r ^ (5 : ℕ) := by
            have : r ^ (4 : ℕ) * 1 ≤ r ^ (4 : ℕ) * r := mul_le_mul_of_nonneg_left hr1.le (by positivity)
            simpa [pow_succ] using this
          have hr5 : r ^ (4 : ℕ) * r = r ^ (5 : ℕ) := by ring
          rw [hlog]
          have hmul : r ^ (2 * α) * Real.log r ≤ r ^ (5 : ℕ) := by
            have := mul_le_mul hra hlogr (Real.log_nonneg hr1.le) (by positivity)
            linarith
          have hra5 : r ^ (2 * α) ≤ r ^ (5 : ℕ) := le_trans hra hr45
          have hr5_nn : 0 ≤ r ^ (5 : ℕ) := by positivity
          have h2θ : r ^ (2 * α) * θ ≤ 2 * r ^ (5 : ℕ) := by
            nlinarith only [hra5, hθ_lt, Real.rpow_pos_of_pos hr0 (2 * α)]
          have hm1 : α * (r ^ (2 * α) * Real.log r) ≤ 2 * r ^ (5 : ℕ) :=
            mul_le_mul hα.2.le hmul (mul_nonneg (Real.rpow_pos_of_pos hr0 _).le (Real.log_nonneg hr1.le)) (by norm_num)
          have hm2 : α * (r ^ (2 * α) * θ) ≤ 4 * r ^ (5 : ℕ) := by
            have := mul_le_mul hα.2.le h2θ (mul_nonneg (Real.rpow_pos_of_pos hr0 _).le hθ_pos.le) (by norm_num)
            linarith only [this]
          linarith only [hra5, hr5_nn, hm1, hm2]
      have hp5 := pow_mul_exp_neg_le (n := 5) (c := A / 2) (by positivity) hr0.le
      have he1 : Real.exp (-((A / 2) * r)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hA_pos, hr0])
      have h1 := mul_le_mul_of_nonneg_right hpoly (Real.exp_pos (-((A / 2) * r))).le
      have h2 : (1 + r ^ (5 : ℕ)) * Real.exp (-((A / 2) * r)) ≤ 1 + (5 / (A / 2)) ^ 5 := by
        have : ((5 : ℕ) : ℝ) = 5 := by norm_num
        rw [this] at hp5; linarith
      nlinarith [show (0 : ℝ) ≤ (5 / (A / 2)) ^ 5 by positivity]
  have hRem_int :
      |(∫ r in Ioi (0 : ℝ),
        (ΨRay t α ((Real.log r : ℂ) + Complex.I * (θ : ℂ)) -
          ΨLin t α ((Real.log r : ℂ) + Complex.I * (θ : ℂ))) *
          Complex.exp (Complex.I * (θ : ℂ))).re| ≤
      ∫ r in Ioi (0 : ℝ),
        (r ^ (2 * α) / 2 + α * r ^ (2 * α) * (|Real.log r| + θ)) * Real.exp (-(A * r)) := by
    refine le_trans (Complex.abs_re_le_norm _) ?_
    refine norm_integral_le_of_norm_le hint_ub_r ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact hpt_rem r hr
  rw [integral_Ioi_comp_div hA_pos] at hRem_int
  have hsub_rem : ∀ u ∈ Ioi (0 : ℝ),
      ((u / A) ^ (2 * α) / 2 + α * (u / A) ^ (2 * α) * (|Real.log (u / A)| + θ)) *
        Real.exp (-(A * (u / A))) =
      A ^ (-(2 * α)) * ((1 / 2 + α * θ) * (u ^ (2 * α) * Real.exp (-u)) +
        α * (u ^ (2 * α) * |Real.log (u / A)| * Real.exp (-u))) := by
    intro u hu
    have hu0 : 0 < u := hu
    rw [Real.div_rpow hu0.le hA_pos.le, mul_div_cancel₀ u hA_pos.ne', Real.rpow_neg hA_pos.le]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hsub_rem, integral_const_mul] at hRem_int
  have hintR1 := (integrableOn_rpow_mul_exp_neg (p := 2 * α) (by linarith)).const_mul (1 / 2 + α * θ)
  have hintR2 : IntegrableOn (fun u : ℝ => α * (u ^ (2 * α) * |Real.log (u / A)| * Real.exp (-u))) (Ioi 0) := by
    have ha := (integrableOn_rpow_log_mul_exp_neg (p := 2 * α) (by linarith [hα.1])).abs
    have hb := (integrableOn_rpow_mul_exp_neg (p := 2 * α) (by linarith [hα.1])).const_mul |Real.log A|
    refine ((ha.add hb).const_mul α).mono' ?_ ?_
    · have hc1 : ContinuousOn (fun u : ℝ => u ^ (2 * α)) (Ioi 0) :=
        ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl (ne_of_gt hx))
      have hc2 : ContinuousOn (fun u : ℝ => |Real.log (u / A)|) (Ioi 0) :=
        (continuousOn_id.div_const A |>.log (fun x hx => (div_pos hx hA_pos).ne')).abs
      exact (continuousOn_const.mul ((hc1.mul hc2).mul
        (Real.continuous_exp.comp continuous_neg).continuousOn)).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      simp only [Pi.add_apply]
      rw [Real.log_div hu0.ne' hA_pos.ne']
      have htri := abs_sub (Real.log u) (Real.log A)
      have habs : |u ^ (2 * α) * Real.log u * Real.exp (-u)| =
          u ^ (2 * α) * |Real.log u| * Real.exp (-u) := by
        rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu0 _), abs_of_pos (Real.exp_pos _)]
      rw [habs]
      have hle := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left htri (Real.rpow_pos_of_pos hu0 (2 * α)).le) (Real.exp_pos (-u)).le
      nlinarith [hα0_pos]
  rw [integral_add hintR1 hintR2, integral_const_mul, integral_const_mul] at hRem_int
  have hlog_rem := integral_rpow_abs_log_div_le (p := 2 * α) (A := A) (by linarith [hα.1]) hA_pos
  have hA_pow : A⁻¹ * A ^ (-(2 * α)) = A ^ (-(2 * α + 1)) := by
    rw [← Real.rpow_neg_one A, ← Real.rpow_add hA_pos]; congr 1; ring
  rw [← mul_assoc, hA_pow] at hRem_int
  have h1 := mul_le_mul_of_nonneg_left hlog_rem hα0_pos.le
  have h2 := mul_le_mul_of_nonneg_left
    (add_le_add (le_refl ((1 / 2 + α * θ) * G (2 * α))) h1) (Real.rpow_nonneg hA_pos.le (-(2 * α + 1)))
  have heq : A ^ (-(2 * α + 1)) * ((1 / 2 + α * θ) * G (2 * α) +
      α * ((Real.log (A / (2 * α)) +
        (2 / 3) * (2 * α + 1) * (2 * α + 2) * (2 * α + 3) / (Real.exp 1 * A ^ 3)) * G (2 * α))) =
    A ^ (-(2 * α + 1)) * G (2 * α) *
      (1 / 2 + α * (Real.log (A / (2 * α)) +
        (2 / 3) * (2 * α + 1) * (2 * α + 2) * (2 * α + 3) / (Real.exp 1 * A ^ 3) + θ)) := by
    ring
  rw [heq] at h2
  dsimp only [G] at h2 ⊢
  exact le_trans hRem_int h2

/-- Part 2 of tail remainder upper bound: reduction from `(t, α)` to `(10, a₀, a₁)`. -/
lemma tail_Rem_ub {t α a₀ a₁ : ℝ}
    (ht : 10 ≤ t) (hα : α ∈ Ioo (1 : ℝ) 2)
    (ha₀ : 1 ≤ a₀) (ha₁ : a₁ ≤ 2) (hα0 : a₀ ≤ α) (hα1 : α ≤ a₁) :
    |(∫ r in Ioi (0 : ℝ),
        (ΨRay t α ((Real.log r : ℂ) + Complex.I * ((Real.pi / (2 * α) : ℝ) : ℂ)) -
          ΨLin t α ((Real.log r : ℂ) + Complex.I * ((Real.pi / (2 * α) : ℝ) : ℂ))) *
          Complex.exp (Complex.I * ((Real.pi / (2 * α) : ℝ) : ℂ))).re| ≤
    t ^ (-(α + 1)) * G α *
      ((10 : ℝ) ^ (-a₀) * (Real.sin (Real.pi / (2 * a₁))) ^ (-(2 * a₁ + 1)) *
        (a₁ + 1) * (a₁ + 2) ^ (a₁ - 1) *
        (1 / 2 + a₁ * (Real.log (10 * Real.sin (Real.pi / (2 * a₀)) / (2 * a₀)) +
          (2 / 3) * (2 * a₁ + 1) * (2 * a₁ + 2) * (2 * a₁ + 3) /
            (Real.exp 1 * (10 * Real.sin (Real.pi / (2 * a₁))) ^ 3) +
          Real.pi / (2 * a₀)))) := by
  have ht0 : 0 < t := by linarith
  have hα0_pos : 0 < α := by linarith [hα.1]
  have ha1_pos : 0 < a₁ := by linarith
  have ha0_pos : 0 < a₀ := by linarith
  set θ := Real.pi / (2 * α)
  set s_th := Real.sin θ
  set A := t * s_th
  have hθ_lo : Real.pi / 6 ≤ θ := by
    dsimp only [θ]; rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith [hα.2, Real.pi_pos]
  have hθ_hi : θ ≤ Real.pi / 2 := by
    dsimp only [θ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [hα.1, Real.pi_pos]
  have hs_lo : (1 / 2 : ℝ) ≤ s_th := by
    dsimp only [s_th]
    rw [← Real.sin_pi_div_six]
    exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [hθ_lo, Real.pi_pos], hθ_hi⟩ hθ_lo
  have hs_pos : 0 < s_th := by linarith
  have hs_le1 : s_th ≤ 1 := Real.sin_le_one θ
  have hA_pos : 0 < A := mul_pos ht0 hs_pos
  have hRem_step1 := tail_Rem_step1 ht hα
  have hs_a1_pos : 0 < Real.sin (Real.pi / (2 * a₁)) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by linarith)) (by
      rw [div_lt_iff₀ (by linarith)]; nlinarith [ha₀, hα0, hα1, Real.pi_pos])
  have hs_mono_lo : Real.sin (Real.pi / (2 * a₁)) ≤ s_th := by
    dsimp only [s_th, θ]
    have hp1 : 0 < Real.pi / (2 * a₁) := div_pos Real.pi_pos (by linarith)
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos],
       by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith [ha₀, hα0, hα1, Real.pi_pos]⟩
      ⟨by linarith [hθ_lo, Real.pi_pos], hθ_hi⟩
      (by rw [div_le_div_iff₀ (by linarith) (by positivity)]; nlinarith [hα1, Real.pi_pos])
  have hs_mono_hi : s_th ≤ Real.sin (Real.pi / (2 * a₀)) := by
    dsimp only [s_th, θ]
    have hp0 : 0 < Real.pi / (2 * a₀) := div_pos Real.pi_pos (by linarith)
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [hθ_lo, Real.pi_pos], hθ_hi⟩
      ⟨by linarith [Real.pi_pos],
       by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith [ha₀, Real.pi_pos]⟩
      (by rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith [hα0, Real.pi_pos])
  have hA_lb : 10 * Real.sin (Real.pi / (2 * a₁)) ≤ A := by
    dsimp only [A]; exact mul_le_mul ht hs_mono_lo hs_a1_pos.le ht0.le
  set Cα : ℝ := 1 / 2 + α * (Real.log (s_th / (2 * α)) +
      (2 / 3) * (2 * α + 1) * (2 * α + 2) * (2 * α + 3) /
        (Real.exp 1 * (10 * Real.sin (Real.pi / (2 * a₁))) ^ 3) + θ)
  have hbr_A : 1 / 2 + α * (Real.log (A / (2 * α)) +
      (2 / 3) * (2 * α + 1) * (2 * α + 2) * (2 * α + 3) / (Real.exp 1 * A ^ 3) + θ) ≤
      Cα + α * Real.log t := by
    have hlogA : Real.log (A / (2 * α)) = Real.log t + Real.log (s_th / (2 * α)) := by
      dsimp only [A]
      rw [mul_div_assoc, Real.log_mul ht0.ne' (div_pos hs_pos (by positivity)).ne']
    have hA3 : (10 * Real.sin (Real.pi / (2 * a₁))) ^ 3 ≤ A ^ 3 :=
      pow_le_pow_left₀ (by positivity) hA_lb 3
    have hdiv3 : (2 / 3) * (2 * α + 1) * (2 * α + 2) * (2 * α + 3) / (Real.exp 1 * A ^ 3) ≤
        (2 / 3) * (2 * α + 1) * (2 * α + 2) * (2 * α + 3) /
          (Real.exp 1 * (10 * Real.sin (Real.pi / (2 * a₁))) ^ 3) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hA3 (Real.exp_pos 1).le)
    have hmul3 := mul_le_mul_of_nonneg_left hdiv3 hα0_pos.le
    dsimp only [Cα]; rw [hlogA]; linarith only [hmul3]
  have hCα_ge1 : 1 ≤ Cα + α * Real.log 10 := by
    have hlog10s : 0 ≤ Real.log (10 * s_th / (2 * α)) := by
      apply Real.log_nonneg; rw [one_le_div (by positivity)]; nlinarith only [hs_lo, hα.2]
    have hlog_eq : Real.log (s_th / (2 * α)) + Real.log 10 = Real.log (10 * s_th / (2 * α)) := by
      rw [← Real.log_mul (div_pos hs_pos (by positivity)).ne' (by norm_num : (10 : ℝ) ≠ 0)]
      congr 1; ring
    have hαθ_val : α * θ = Real.pi / 2 := by dsimp only [θ]; field_simp
    have hnn3 : 0 ≤ (2 / 3) * (2 * α + 1) * (2 * α + 2) * (2 * α + 3) /
        (Real.exp 1 * (10 * Real.sin (Real.pi / (2 * a₁))) ^ 3) := by positivity
    dsimp only [Cα]
    have heqC : 1 / 2 + α * (Real.log (s_th / (2 * α)) +
        (2 / 3) * (2 * α + 1) * (2 * α + 2) * (2 * α + 3) /
          (Real.exp 1 * (10 * Real.sin (Real.pi / (2 * a₁))) ^ 3) + θ) + α * Real.log 10 =
      1 / 2 + α * Real.log (10 * s_th / (2 * α)) +
        α * ((2 / 3) * (2 * α + 1) * (2 * α + 2) * (2 * α + 3) /
          (Real.exp 1 * (10 * Real.sin (Real.pi / (2 * a₁))) ^ 3)) + α * θ := by
      rw [← hlog_eq]; ring
    rw [heqC, hαθ_val]
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have h1 := mul_nonneg hα0_pos.le hlog10s
    have h2 := mul_nonneg hα0_pos.le hnn3
    linarith only [hpi, h1, h2]
  have ht_red := add_log_div_rpow_le ht hα.1.le hCα_ge1
  have hA_split : A ^ (-(2 * α + 1)) = t ^ (-(α + 1)) * t ^ (-α) * s_th ^ (-(2 * α + 1)) := by
    dsimp only [A]; rw [Real.mul_rpow ht0.le hs_pos.le, ← Real.rpow_add ht0]; congr 2; ring
  have hCα10_eq : Cα + α * Real.log 10 =
      1 / 2 + α * (Real.log (10 * s_th / (2 * α)) +
        (2 / 3) * (2 * α + 1) * (2 * α + 2) * (2 * α + 3) /
          (Real.exp 1 * (10 * Real.sin (Real.pi / (2 * a₁))) ^ 3) + θ) := by
    dsimp only [Cα]
    rw [show 10 * s_th / (2 * α) = 10 * (s_th / (2 * α)) by ring,
      Real.log_mul (by norm_num : (10 : ℝ) ≠ 0) (div_pos hs_pos (by positivity)).ne']
    ring
  have h10_mono : (10 : ℝ) ^ (-α) ≤ (10 : ℝ) ^ (-a₀) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hsth_pow : s_th ^ (-(2 * α + 1)) ≤ (Real.sin (Real.pi / (2 * a₁))) ^ (-(2 * a₁ + 1)) := by
    calc s_th ^ (-(2 * α + 1))
        ≤ s_th ^ (-(2 * a₁ + 1)) :=
          Real.rpow_le_rpow_of_exponent_ge hs_pos hs_le1 (by linarith)
      _ ≤ (Real.sin (Real.pi / (2 * a₁))) ^ (-(2 * a₁ + 1)) := by
          rw [Real.rpow_neg hs_pos.le, Real.rpow_neg hs_a1_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hs_a1_pos _)
            (Real.rpow_le_rpow hs_a1_pos.le hs_mono_lo (by linarith))
  have hG2 := G_two_mul_le hα
  have ha2_pow : (α + 1) * (α + 2) ^ (α - 1) ≤ (a₁ + 1) * (a₁ + 2) ^ (a₁ - 1) := by
    have h1 : (α + 2) ^ (α - 1) ≤ (a₁ + 2) ^ (a₁ - 1) := by
      calc (α + 2) ^ (α - 1) ≤ (a₁ + 2) ^ (α - 1) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by linarith [hα.1])
        _ ≤ (a₁ + 2) ^ (a₁ - 1) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    exact mul_le_mul (by linarith) h1 (Real.rpow_nonneg (by linarith) _) (by linarith)
  have hbr_mono : Cα + α * Real.log 10 ≤
      1 / 2 + a₁ * (Real.log (10 * Real.sin (Real.pi / (2 * a₀)) / (2 * a₀)) +
        (2 / 3) * (2 * a₁ + 1) * (2 * a₁ + 2) * (2 * a₁ + 3) /
          (Real.exp 1 * (10 * Real.sin (Real.pi / (2 * a₁))) ^ 3) +
        Real.pi / (2 * a₀)) := by
    rw [hCα10_eq]
    have hl_le : Real.log (10 * s_th / (2 * α)) ≤ Real.log (10 * Real.sin (Real.pi / (2 * a₀)) / (2 * a₀)) := by
      apply Real.log_le_log (by positivity)
      exact div_le_div₀ (by linarith only [hs_pos, hs_mono_hi]) (by nlinarith only [hs_mono_hi]) (by positivity) (by linarith)
    have hp_le : (2 / 3) * (2 * α + 1) * (2 * α + 2) * (2 * α + 3) /
        (Real.exp 1 * (10 * Real.sin (Real.pi / (2 * a₁))) ^ 3) ≤
        (2 / 3) * (2 * a₁ + 1) * (2 * a₁ + 2) * (2 * a₁ + 3) /
          (Real.exp 1 * (10 * Real.sin (Real.pi / (2 * a₁))) ^ 3) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h3 : (2 * α + 1) * (2 * α + 2) ≤ (2 * a₁ + 1) * (2 * a₁ + 2) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      have h4 := mul_le_mul h3 (by linarith : 2 * α + 3 ≤ 2 * a₁ + 3) (by linarith) (by positivity)
      linarith only [h4]
    have hθ_le : θ ≤ Real.pi / (2 * a₀) := by
      dsimp only [θ]; exact div_le_div_of_nonneg_left Real.pi_pos.le (by linarith) (by linarith)
    have hlog_nn : 0 ≤ Real.log (10 * s_th / (2 * α)) := by
      apply Real.log_nonneg; rw [one_le_div (by positivity)]; nlinarith only [hs_lo, hα.2]
    have hinner_nn : 0 ≤ Real.log (10 * s_th / (2 * α)) +
        (2 / 3) * (2 * α + 1) * (2 * α + 2) * (2 * α + 3) /
          (Real.exp 1 * (10 * Real.sin (Real.pi / (2 * a₁))) ^ 3) + θ := by
      have h1 : 0 ≤ (2 / 3) * (2 * α + 1) * (2 * α + 2) * (2 * α + 3) /
          (Real.exp 1 * (10 * Real.sin (Real.pi / (2 * a₁))) ^ 3) := by positivity
      have h2 : 0 ≤ θ := by dsimp only [θ]; positivity
      linarith only [hlog_nn, h1, h2]
    have hinner_le : Real.log (10 * s_th / (2 * α)) +
        (2 / 3) * (2 * α + 1) * (2 * α + 2) * (2 * α + 3) /
          (Real.exp 1 * (10 * Real.sin (Real.pi / (2 * a₁))) ^ 3) + θ ≤
        Real.log (10 * Real.sin (Real.pi / (2 * a₀)) / (2 * a₀)) +
        (2 / 3) * (2 * a₁ + 1) * (2 * a₁ + 2) * (2 * a₁ + 3) /
          (Real.exp 1 * (10 * Real.sin (Real.pi / (2 * a₁))) ^ 3) + Real.pi / (2 * a₀) :=
      by linarith only [hl_le, hp_le, hθ_le]
    have hmul := mul_le_mul hα1 hinner_le hinner_nn ha1_pos.le
    linarith only [hmul]
  have hG2_pos : 0 < G (2 * α) := G_pos (by linarith)
  have hG_pos : 0 < G α := G_pos hα0_pos.le
  calc |(∫ r in Ioi (0 : ℝ),
        (ΨRay t α ((Real.log r : ℂ) + Complex.I * (θ : ℂ)) -
          ΨLin t α ((Real.log r : ℂ) + Complex.I * (θ : ℂ))) *
          Complex.exp (Complex.I * (θ : ℂ))).re|
      ≤ A ^ (-(2 * α + 1)) * G (2 * α) *
          (1 / 2 + α * (Real.log (A / (2 * α)) +
            (2 / 3) * (2 * α + 1) * (2 * α + 2) * (2 * α + 3) / (Real.exp 1 * A ^ 3) + θ)) :=
        hRem_step1
    _ ≤ A ^ (-(2 * α + 1)) * G (2 * α) * (Cα + α * Real.log t) :=
        mul_le_mul_of_nonneg_left hbr_A (mul_nonneg (Real.rpow_nonneg hA_pos.le _) hG2_pos.le)
    _ = t ^ (-(α + 1)) * G (2 * α) * s_th ^ (-(2 * α + 1)) * (t ^ (-α) * (Cα + α * Real.log t)) := by
        rw [hA_split]; ring
    _ ≤ t ^ (-(α + 1)) * G (2 * α) * s_th ^ (-(2 * α + 1)) * ((10 : ℝ) ^ (-α) * (Cα + α * Real.log 10)) :=
        mul_le_mul_of_nonneg_left ht_red
          (mul_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) hG2_pos.le) (Real.rpow_nonneg hs_pos.le _))
    _ = t ^ (-(α + 1)) * (G (2 * α) * (s_th ^ (-(2 * α + 1)) * ((10 : ℝ) ^ (-α) * (Cα + α * Real.log 10)))) := by
        ring
    _ ≤ t ^ (-(α + 1)) * (((α + 1) * (α + 2) ^ (α - 1) * G α) *
          (s_th ^ (-(2 * α + 1)) * ((10 : ℝ) ^ (-α) * (Cα + α * Real.log 10)))) := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht0.le _)
        exact mul_le_mul_of_nonneg_right hG2
          (mul_nonneg (Real.rpow_nonneg hs_pos.le _)
            (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (by linarith only [hCα_ge1])))
    _ = t ^ (-(α + 1)) * G α *
          (((10 : ℝ) ^ (-α) * s_th ^ (-(2 * α + 1))) *
            (((α + 1) * (α + 2) ^ (α - 1)) * (Cα + α * Real.log 10))) := by ring
    _ ≤ t ^ (-(α + 1)) * G α *
          (((10 : ℝ) ^ (-a₀) * (Real.sin (Real.pi / (2 * a₁))) ^ (-(2 * a₁ + 1))) *
            (((a₁ + 1) * (a₁ + 2) ^ (a₁ - 1)) *
              (1 / 2 + a₁ * (Real.log (10 * Real.sin (Real.pi / (2 * a₀)) / (2 * a₀)) +
                (2 / 3) * (2 * a₁ + 1) * (2 * a₁ + 2) * (2 * a₁ + 3) /
                  (Real.exp 1 * (10 * Real.sin (Real.pi / (2 * a₁))) ^ 3) +
                Real.pi / (2 * a₀))))) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.rpow_nonneg ht0.le _) hG_pos.le)
        apply mul_le_mul
        · exact mul_le_mul h10_mono hsth_pow (Real.rpow_nonneg hs_pos.le _)
            (Real.rpow_nonneg (by norm_num) _)
        · exact mul_le_mul ha2_pow hbr_mono (by linarith only [hCα_ge1])
            (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _))
        · exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _))
            (by linarith only [hCα_ge1])
        · exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hs_a1_pos.le _)
    _ = t ^ (-(α + 1)) * G α *
          ((10 : ℝ) ^ (-a₀) * (Real.sin (Real.pi / (2 * a₁))) ^ (-(2 * a₁ + 1)) *
            (a₁ + 1) * (a₁ + 2) ^ (a₁ - 1) *
            (1 / 2 + a₁ * (Real.log (10 * Real.sin (Real.pi / (2 * a₀)) / (2 * a₀)) +
              (2 / 3) * (2 * a₁ + 1) * (2 * a₁ + 2) * (2 * a₁ + 3) /
                (Real.exp 1 * (10 * Real.sin (Real.pi / (2 * a₁))) ^ 3) +
              Real.pi / (2 * a₀)))) := by ring

/-- Main analytical tail reduction: for `t ≥ 10`, `α ∈ (1, 2) ∩ [a₀, a₁]`, `0 ≤ H t α` follows
    from one single explicit inequality on `[a₀, a₁]`. -/
lemma H_nonneg_of_tail_subinterval {t α a₀ a₁ : ℝ}
    (ht : 10 ≤ t) (hα : α ∈ Ioo (1 : ℝ) 2)
    (ha₀ : 1 ≤ a₀) (ha₁ : a₁ ≤ 2) (hα0 : a₀ ≤ α) (hα1 : α ≤ a₁)
    (hineq :
      (10 : ℝ) ^ (-a₀) * (Real.sin (Real.pi / (2 * a₁))) ^ (-(2 * a₁ + 1)) *
        (a₁ + 1) * (a₁ + 2) ^ (a₁ - 1) *
        (1 / 2 + a₁ * (Real.log (10 * Real.sin (Real.pi / (2 * a₀)) / (2 * a₀)) +
          (2 / 3) * (2 * a₁ + 1) * (2 * a₁ + 2) * (2 * a₁ + 3) /
            (Real.exp 1 * (10 * Real.sin (Real.pi / (2 * a₁))) ^ 3) +
          Real.pi / (2 * a₀)))
      ≤ Real.sin (a₁ * Real.pi / 2) * (a₀ * Real.log (10 / (a₁ + 1)) + 1) +
        (-Real.cos (a₀ * Real.pi / 2)) * (a₀ * Real.pi / 2)) :
    0 ≤ H t α := by
  have ht0 : 0 < t := by linarith
  have hα0_pos : 0 < α := by linarith [hα.1]
  set θ := Real.pi / (2 * α)
  have hc : 0 < t / 4 := by positivity
  set C : ℝ := 1 * (300 * (1 + t) * (1 + (6 / (t / 4)) ^ 6))
  have hθ0 : 0 ≤ θ := by dsimp only [θ]; positivity
  have hθ_lo : Real.pi / 6 ≤ θ := by
    dsimp only [θ]; rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith [hα.2, Real.pi_pos]
  have hθ_hi : θ ≤ Real.pi / 2 := by
    dsimp only [θ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [hα.1, Real.pi_pos]
  have hθpi : |θ| ≤ Real.pi := by rw [abs_of_nonneg hθ0]; linarith [hθ_hi, Real.pi_pos]
  have hsin_lo : (1 / 2 : ℝ) ≤ Real.sin θ := by
    rw [← Real.sin_pi_div_six]
    exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [hθ_lo, Real.pi_pos], hθ_hi⟩ hθ_lo
  have hint_ray : IntegrableOn
      (fun r : ℝ => ΨRay t α ((Real.log r : ℂ) + Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)))
      (Ioi 0) := by
    refine (const_mul_exp_neg_integrableOn hc C).mono' ?_ ?_
    · have hcL : ContinuousOn (fun r : ℝ => (Real.log r : ℂ) + Complex.I * (θ : ℂ)) (Ioi 0) :=
        (Complex.continuous_ofReal.continuousOn.comp (continuousOn_id.log (fun x hx => ne_of_gt hx))
          (mapsTo_univ _ _)).add continuousOn_const
      exact (((by unfold ΨRay; fun_prop : Continuous (ΨRay t α)).continuousOn.comp hcL (mapsTo_univ _ _)).mul
        continuousOn_const).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 < r := hr
      rw [norm_mul, show ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _, mul_one]
      have hE : ‖Complex.exp (-Complex.exp ((α : ℂ) * ((Real.log r : ℂ) + Complex.I * θ)) +
          Complex.I * (t : ℂ) * Complex.exp ((Real.log r : ℂ) + Complex.I * θ))‖ ≤
          1 * Real.exp (-(2 * (t / 4) * r)) := by
        rw [one_mul, Complex.norm_exp, Complex.add_re, Complex.neg_re, re_cexp_mul_L hr0,
          re_I_mul_t_mul_cexp_L hr0]
        have hαθ : α * θ = Real.pi / 2 := by dsimp only [θ]; field_simp
        rw [hαθ, Real.cos_pi_div_two, mul_zero, neg_zero, zero_add]
        apply Real.exp_le_exp.mpr; nlinarith [mul_pos ht0 hr0]
      exact (ΨRay_bounds hc hr0 hα.1.le hα.2.le hθpi ht0.le (by norm_num) hE).1
  have hint_lin : IntegrableOn
      (fun r : ℝ => ΨLin t α ((Real.log r : ℂ) + Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)))
      (Ioi 0) := by
    refine (const_mul_exp_neg_integrableOn hc C).mono' ?_ ?_
    · have hcL : ContinuousOn (fun r : ℝ => (Real.log r : ℂ) + Complex.I * (θ : ℂ)) (Ioi 0) :=
        (Complex.continuous_ofReal.continuousOn.comp (continuousOn_id.log (fun x hx => ne_of_gt hx))
          (mapsTo_univ _ _)).add continuousOn_const
      exact (((by unfold ΨLin; fun_prop : Continuous (ΨLin t α)).continuousOn.comp hcL (mapsTo_univ _ _)).mul
        continuousOn_const).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 < r := hr
      rw [norm_mul, show ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _, mul_one]
      have hE : ‖Complex.exp (Complex.I * (t : ℂ) * Complex.exp ((Real.log r : ℂ) + Complex.I * θ))‖ ≤
          1 * Real.exp (-(2 * (t / 4) * r)) := by
        rw [one_mul, Complex.norm_exp, re_I_mul_t_mul_cexp_L hr0]
        apply Real.exp_le_exp.mpr; nlinarith [mul_pos ht0 hr0]
      exact (ΨLin_bounds hc hr0 hα.1.le hα.2.le hθpi ht0.le (by norm_num) hE).1
  set Lead : ℝ := (∫ r in Ioi (0 : ℝ),
      ΨLin t α ((Real.log r : ℂ) + Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ))).re
  set Rem : ℝ := (∫ r in Ioi (0 : ℝ),
      (ΨRay t α ((Real.log r : ℂ) + Complex.I * (θ : ℂ)) -
        ΨLin t α ((Real.log r : ℂ) + Complex.I * (θ : ℂ))) *
        Complex.exp (Complex.I * (θ : ℂ))).re
  have hsplit : H t α = Lead + Rem := by
    rw [H_eq_ray_pi_div_two_mul ht0 hα]
    dsimp only [Lead, Rem]
    rw [← linear_ray_rotation ht0 hα, ← Complex.add_re]
    have hdiff_int : IntegrableOn
        (fun r : ℝ => (ΨRay t α ((Real.log r : ℂ) + Complex.I * (θ : ℂ)) -
          ΨLin t α ((Real.log r : ℂ) + Complex.I * (θ : ℂ))) * Complex.exp (Complex.I * (θ : ℂ)))
        (Ioi 0) :=
      (hint_ray.sub hint_lin).congr_fun (fun r _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
    rw [← integral_add hint_lin hdiff_int]
    congr 2; ext r; ring
  have hLead := tail_Lead_lb ht hα ha₀ ha₁ hα0 hα1
  have hRem := tail_Rem_ub ht hα ha₀ ha₁ hα0 hα1
  have hG_pos : 0 < G α := G_pos hα0_pos.le
  have hle_final : |Rem| ≤ Lead := le_trans hRem
    (le_trans (mul_le_mul_of_nonneg_left hineq (mul_nonneg (Real.rpow_nonneg ht0.le _) hG_pos.le)) hLead)
  rw [hsplit]
  linarith [neg_abs_le Rem]

/-! ### Section 4A: `r = exp s` Substitution Along `θ = π / 6`, Tail Bounds, Midpoint Rule, and `|K''|` -/

/-- Complex integrand along `θ = π / 6` after `r = exp s` (`dr = exp s ds`). -/
noncomputable def K6 (t α s : ℝ) : ℂ :=
  ΨRay t α ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ)) *
    Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ)) * ((Real.exp s : ℝ) : ℂ)

/-- Real integrand `k6 t α s = (K6 t α s).re`. -/
noncomputable def k6 (t α s : ℝ) : ℝ := (K6 t α s).re

lemma integrable_K6 {t α : ℝ} (ht : 0 ≤ t) (hα : α ∈ Ioo (1 : ℝ) 2) :
    Integrable (fun s : ℝ => K6 t α s) := by
  have hint_r : IntegrableOn
      (fun r : ℝ => ΨRay t α ((Real.log r : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ))) (Ioi 0) := by
    set C : ℝ := Real.exp (1 / 2) * (300 * (1 + t) * (1 + (6 / (1 / 4 : ℝ)) ^ 6))
    refine (const_mul_exp_neg_integrableOn (by norm_num : (0 : ℝ) < 1 / 4) C).mono' ?_ ?_
    · have hcL : ContinuousOn (fun r : ℝ => (Real.log r : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ)) (Ioi 0) :=
        (Complex.continuous_ofReal.continuousOn.comp (continuousOn_id.log (fun x hx => ne_of_gt hx))
          (mapsTo_univ _ _)).add continuousOn_const
      exact (((by unfold ΨRay; fun_prop : Continuous (ΨRay t α)).continuousOn.comp hcL (mapsTo_univ _ _)).mul
        continuousOn_const).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 < r := hr
      rw [norm_mul, show ‖Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ))‖ = 1 by
        rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _, mul_one]
      have hE : ‖Complex.exp (-Complex.exp ((α : ℂ) * ((Real.log r : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ))) +
          Complex.I * (t : ℂ) * Complex.exp ((Real.log r : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ)))‖ ≤
          Real.exp (1 / 2) * Real.exp (-(2 * (1 / 4 : ℝ) * r)) := by
        rw [Complex.norm_exp, Complex.add_re, Complex.neg_re, re_cexp_mul_L hr0, re_I_mul_t_mul_cexp_L hr0]
        have hcos : (1 / 2 : ℝ) ≤ Real.cos (α * (Real.pi / 6)) := by
          rw [← Real.cos_pi_div_three]
          exact Real.strictAntiOn_cos.antitoneOn
            ⟨by nlinarith [hα.1, Real.pi_pos], by nlinarith [hα.2, Real.pi_pos]⟩
            ⟨by positivity, by linarith [Real.pi_pos]⟩ (by nlinarith [hα.2, Real.pi_pos])
        have hsin : 0 ≤ Real.sin (Real.pi / 6) := by rw [Real.sin_pi_div_six]; norm_num
        have hrα : Real.exp (-(r ^ α / 2)) ≤ Real.exp (1 / 2) * Real.exp (-(r / 2)) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
          by_cases hr1 : r ≤ 1
          · linarith [Real.rpow_nonneg hr0.le α]
          · push Not at hr1
            have : r ≤ r ^ α := by
              calc r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
                _ ≤ r ^ α := Real.rpow_le_rpow_of_exponent_le hr1.le hα.1.le
            linarith
        have hle : -(r ^ α * Real.cos (α * (Real.pi / 6))) + -(t * r * Real.sin (Real.pi / 6)) ≤ -(r ^ α / 2) := by
          nlinarith [Real.rpow_pos_of_pos hr0 α, mul_nonneg ht hr0.le]
        calc Real.exp (-(r ^ α * Real.cos (α * (Real.pi / 6))) + -(t * r * Real.sin (Real.pi / 6)))
            ≤ Real.exp (-(r ^ α / 2)) := Real.exp_le_exp.mpr hle
          _ ≤ Real.exp (1 / 2) * Real.exp (-(r / 2)) := hrα
          _ = Real.exp (1 / 2) * Real.exp (-(2 * (1 / 4 : ℝ) * r)) := by congr 2; ring
      exact (ΨRay_bounds (c := 1 / 4) (by norm_num) hr0 hα.1.le hα.2.le
        (by rw [abs_of_pos (by positivity)]; linarith [Real.pi_pos]) ht (Real.exp_pos _).le hE).1
  -- Direct bound on ℝ: for s ≤ 0, ‖K6‖ ≤ 10 * exp s; for s > 0, ‖K6‖ ≤ C * exp(s) * exp(-exp(s)/4)
  have hcont : Continuous (K6 t α) := by unfold K6 ΨRay; fun_prop
  have hmem_Iio : IntegrableOn (K6 t α) (Iic 0) := by
    have hdom : IntegrableOn (fun s : ℝ => 10 * Real.exp s) (Iic 0) := by
      have h := integrableOn_exp_mul_Iic (a := (1 : ℝ)) (by norm_num) (0 : ℝ)
      exact (h.congr_fun (fun s _ => by simp) measurableSet_Iic).const_mul 10
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
    have hs0 : s ≤ 0 := hs
    have hr0 : 0 < Real.exp s := Real.exp_pos s
    have hr1 : Real.exp s ≤ 1 := Real.exp_le_one_iff.mpr hs0
    have hlog : Real.log (Real.exp s) = s := Real.log_exp s
    dsimp only [K6, ΨRay]
    rw [norm_mul, norm_mul, show ‖Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ))‖ = 1 by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, norm_mul]
    have hE1 : ‖Complex.exp (-Complex.exp ((α : ℂ) * ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ))) +
        Complex.I * (t : ℂ) * Complex.exp ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ)))‖ ≤ 1 := by
      rw [← hlog, Complex.norm_exp, Complex.add_re, Complex.neg_re, re_cexp_mul_L hr0, re_I_mul_t_mul_cexp_L hr0]
      have hcos : 0 ≤ Real.cos (α * (Real.pi / 6)) :=
        Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [hα.1, Real.pi_pos], by nlinarith [hα.2, Real.pi_pos]⟩
      have hsin : 0 ≤ Real.sin (Real.pi / 6) := by rw [Real.sin_pi_div_six]; norm_num
      exact Real.exp_le_one_iff.mpr (by nlinarith [Real.rpow_pos_of_pos hr0 α, mul_nonneg ht hr0.le])
    have hP : ‖1 + (α : ℂ) * Complex.exp ((α : ℂ) * ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ))) *
        ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ))‖ ≤ 10 := by
      have hW : ‖Complex.exp ((α : ℂ) * ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ)))‖ = (Real.exp s) ^ α := by
        simpa [hlog] using norm_cexp_mul_L (α := α) (θ := Real.pi / 6) hr0
      have hL : ‖(s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ)‖ ≤ |s| + 1 := by
        have h := norm_add_le (s : ℂ) (Complex.I * ((Real.pi / 6 : ℝ) : ℂ))
        rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs, show |Real.pi / 6| = Real.pi / 6 from abs_of_pos (by positivity)] at h
        linarith [Real.pi_lt_four]
      have hWL : (Real.exp s) ^ α * |s| ≤ 1 := by
        have h1 := abs_rpow_mul_log_le_one hr0 hr1 hα.1.le
        rwa [hlog, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr0 α)] at h1
      have hW1 : (Real.exp s) ^ α ≤ 1 := Real.rpow_le_one hr0.le hr1 (by linarith [hα.1])
      have hαn : ‖(α : ℂ)‖ ≤ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hα.1])]; linarith [hα.2]
      calc ‖1 + (α : ℂ) * Complex.exp ((α : ℂ) * ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ))) *
              ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ))‖
          ≤ ‖(1 : ℂ)‖ + ‖(α : ℂ) * Complex.exp ((α : ℂ) * ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ))) *
              ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ))‖ := norm_add_le _ _
        _ = 1 + ‖(α : ℂ)‖ * ((Real.exp s) ^ α * ‖(s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ)‖) := by
            rw [norm_one, norm_mul, norm_mul, hW]; ring
        _ ≤ 1 + 2 * ((Real.exp s) ^ α * (|s| + 1)) := by
            have hmul := mul_le_mul hαn (mul_le_mul_of_nonneg_left hL (Real.rpow_pos_of_pos hr0 α).le)
              (by positivity) (by norm_num)
            linarith
        _ = 1 + 2 * ((Real.exp s) ^ α * |s|) + 2 * (Real.exp s) ^ α := by ring
        _ ≤ 10 := by linarith
    have hprod : ‖1 + (α : ℂ) * Complex.exp ((α : ℂ) * ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ))) *
        ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ))‖ *
        ‖Complex.exp (-Complex.exp ((α : ℂ) * ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ))) +
          Complex.I * (t : ℂ) * Complex.exp ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ)))‖ ≤ 10 := by
      have := mul_le_mul hP hE1 (norm_nonneg _) (by norm_num)
      linarith
    exact mul_le_mul_of_nonneg_right hprod hr0.le
  have hmem_Ioi : IntegrableOn (K6 t α) (Ioi 0) := by
    -- On s > 0, r = exp s > 1, ‖K6‖ ≤ 2049 * exp(-(7/16) * r) * r ≤ 2049 * exp(-(7/16) * s) * (4 / (7/16)) ...
    -- Even simpler: exp(s) >= 1 + s >= s, and r * exp(-(7/16)*r) <= (16/7) * exp(-(7/32)*r) <= (16/7) * exp(-(7/32)*s)!
    have hdom := const_mul_exp_neg_integrableOn (c := 7 / 32) (by norm_num) (2049 * (32 / 7))
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hs
    have hr0 : 0 < Real.exp s := Real.exp_pos s
    have hr1 : 1 ≤ Real.exp s := Real.one_le_exp hs0.le
    have hlog : Real.log (Real.exp s) = s := Real.log_exp s
    dsimp only [K6, ΨRay]
    rw [norm_mul, norm_mul, show ‖Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ))‖ = 1 by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, norm_mul]
    set r := Real.exp s
    have hW : ‖Complex.exp ((α : ℂ) * ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ)))‖ = r ^ α := by
      rw [← hlog]; exact norm_cexp_mul_L hr0
    have hL : ‖(s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ)‖ ≤ r := by
      have h := norm_add_le (s : ℂ) (Complex.I * ((Real.pi / 6 : ℝ) : ℂ))
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at h
      have hsr : s + 1 ≤ r := Real.add_one_le_exp s
      linarith [Real.pi_lt_four]
    have hra_ge : r ≤ r ^ α := by
      calc r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
        _ ≤ r ^ α := Real.rpow_le_rpow_of_exponent_le hr1 hα.1.le
    have hE : ‖Complex.exp (-Complex.exp ((α : ℂ) * ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ))) +
        Complex.I * (t : ℂ) * Complex.exp ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ)))‖ ≤
        Real.exp (-(r ^ α / 2)) := by
      rw [← hlog, Complex.norm_exp, Complex.add_re, Complex.neg_re, re_cexp_mul_L hr0, re_I_mul_t_mul_cexp_L hr0]
      have hcos : (1 / 2 : ℝ) ≤ Real.cos (α * (Real.pi / 6)) := by
        rw [← Real.cos_pi_div_three]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨by nlinarith [hα.1, Real.pi_pos], by nlinarith [hα.2, Real.pi_pos]⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ (by nlinarith [hα.2, Real.pi_pos])
      have hsin : 0 ≤ Real.sin (Real.pi / 6) := by rw [Real.sin_pi_div_six]; norm_num
      apply Real.exp_le_exp.mpr
      nlinarith [Real.rpow_pos_of_pos hr0 α, mul_nonneg ht hr0.le]
    have hP : ‖1 + (α : ℂ) * Complex.exp ((α : ℂ) * ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ))) *
        ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ))‖ ≤ 1 + 2 * (r ^ α) ^ 2 := by
      have hαn : ‖(α : ℂ)‖ ≤ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hα.1])]; linarith [hα.2]
      calc ‖1 + (α : ℂ) * Complex.exp ((α : ℂ) * ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ))) *
              ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ))‖
          ≤ 1 + ‖(α : ℂ)‖ * (r ^ α * ‖(s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ)‖) := by
            have := norm_add_le (1 : ℂ) ((α : ℂ) * Complex.exp ((α : ℂ) * ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ))) *
              ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ)))
            rw [norm_one, norm_mul, norm_mul, hW] at this; linarith
        _ ≤ 1 + 2 * (r ^ α * r) := by
            have := mul_le_mul hαn (mul_le_mul_of_nonneg_left hL (Real.rpow_pos_of_pos hr0 α).le)
              (by positivity) (by norm_num)
            linarith
        _ ≤ 1 + 2 * (r ^ α) ^ 2 := by
            have : r ^ α * r ≤ r ^ α * r ^ α := mul_le_mul_of_nonneg_left hra_ge (Real.rpow_pos_of_pos hr0 α).le
            nlinarith
    have hy2 : (r ^ α) ^ 2 * Real.exp (-(r ^ α / 16)) ≤ 1024 := by
      have h1 := pow_mul_exp_neg_le (n := 2) (c := (1 : ℝ) / 16) (by norm_num) (Real.rpow_pos_of_pos hr0 α).le
      have heq1 : (1 : ℝ) / 16 * r ^ α = r ^ α / 16 := by ring
      have heq2 : ((2 : ℕ) : ℝ) / ((1 : ℝ) / 16) = 32 := by norm_num
      rw [heq1, heq2] at h1; norm_num at h1; exact h1
    have hsplitE : Real.exp (-(r ^ α / 2)) = Real.exp (-(r ^ α / 16)) * Real.exp (-((7 / 16 : ℝ) * r ^ α)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hPE : (1 + 2 * (r ^ α) ^ 2) * Real.exp (-(r ^ α / 2)) ≤ 2049 * Real.exp (-((7 / 16 : ℝ) * r)) := by
      rw [hsplitE, ← mul_assoc]
      have h1 : (1 + 2 * (r ^ α) ^ 2) * Real.exp (-(r ^ α / 16)) ≤ 2049 := by
        have he1 : Real.exp (-(r ^ α / 16)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Real.rpow_pos_of_pos hr0 α])
        linarith
      have h2 : Real.exp (-((7 / 16 : ℝ) * r ^ α)) ≤ Real.exp (-((7 / 16 : ℝ) * r)) :=
        Real.exp_le_exp.mpr (by linarith)
      exact mul_le_mul h1 h2 (Real.exp_pos _).le (by norm_num)
    have hrE : r * Real.exp (-((7 / 16 : ℝ) * r)) ≤ (32 / 7) * Real.exp (-((7 / 32 : ℝ) * s)) := by
      have hs_le : s ≤ r := by linarith [Real.add_one_le_exp s]
      have hsp : Real.exp (-((7 / 16 : ℝ) * r)) = Real.exp (-((7 / 32 : ℝ) * r)) * Real.exp (-((7 / 32 : ℝ) * r)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsp, ← mul_assoc]
      have hm1 : r * Real.exp (-((7 / 32 : ℝ) * r)) ≤ 32 / 7 := by
        have h := mul_exp_neg_le (c := (7 : ℝ) / 32) (by norm_num) hr0.le
        have : (1 : ℝ) / (7 / 32) = 32 / 7 := by norm_num
        rwa [this] at h
      have hm2 : Real.exp (-((7 / 32 : ℝ) * r)) ≤ Real.exp (-((7 / 32 : ℝ) * s)) :=
        Real.exp_le_exp.mpr (by linarith)
      exact mul_le_mul hm1 hm2 (Real.exp_pos _).le (by norm_num)
    calc ‖1 + (α : ℂ) * Complex.exp ((α : ℂ) * ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ))) *
            ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ))‖ *
          ‖Complex.exp (-Complex.exp ((α : ℂ) * ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ))) +
            Complex.I * (t : ℂ) * Complex.exp ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ)))‖ * r
        ≤ ((1 + 2 * (r ^ α) ^ 2) * Real.exp (-(r ^ α / 2))) * r :=
          mul_le_mul_of_nonneg_right (mul_le_mul hP hE (norm_nonneg _) (by positivity)) hr0.le
      _ ≤ (2049 * Real.exp (-((7 / 16 : ℝ) * r))) * r :=
          mul_le_mul_of_nonneg_right hPE hr0.le
      _ = 2049 * (r * Real.exp (-((7 / 16 : ℝ) * r))) := by ring
      _ ≤ 2049 * ((32 / 7) * Real.exp (-((7 / 32 : ℝ) * s))) :=
          mul_le_mul_of_nonneg_left hrE (by norm_num)
      _ = 2049 * (32 / 7) * Real.exp (-((7 / 32 : ℝ) * s)) := by ring
  have hunion : Iic (0 : ℝ) ∪ Ioi (0 : ℝ) = univ := Iic_union_Ioi
  rw [← integrableOn_univ, ← hunion]
  exact hmem_Iio.union hmem_Ioi

lemma H_eq_integral_k6 {t α : ℝ} (ht : 0 ≤ t) (hα : α ∈ Ioo (1 : ℝ) 2) :
    H t α = ∫ s : ℝ, k6 t α s := by
  rw [H_eq_ray_pi_div_six ht hα]
  have himg : Real.exp '' (univ : Set ℝ) = Ioi (0 : ℝ) := by
    ext r; constructor
    · rintro ⟨s, _, rfl⟩; exact Real.exp_pos s
    · intro hr; exact ⟨Real.log r, trivial, Real.exp_log hr⟩
  have hsub := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (f := Real.exp) (f' := Real.exp)
    (fun s _ => (Real.hasDerivAt_exp s).hasDerivWithinAt)
    (fun _ _ _ _ h => Real.exp_injective h)
    (fun r : ℝ => ΨRay t α ((Real.log r : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ)))
  rw [himg, setIntegral_univ] at hsub
  rw [hsub]
  have heq : (fun s : ℝ => |Real.exp s| •
      (ΨRay t α ((Real.log (Real.exp s) : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ)))) = K6 t α := by
    ext s
    rw [abs_of_pos (Real.exp_pos s), Real.log_exp, Complex.real_smul]
    dsimp only [K6]; ring
  rw [heq, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (integrable_K6 ht hα)]
  rfl

/-- Left `s`-tail bound: for `A_s ≤ 0`, `|∫_{(-∞, A_s]} k6| ≤ exp(A_s) + (-A_s + 3/2) * exp(2 A_s)`. -/
lemma left_tail_k6_bound {t α A_s : ℝ} (ht : 0 ≤ t) (hα : α ∈ Ioo (1 : ℝ) 2) (hA : A_s ≤ 0) :
    |∫ s in Iic A_s, k6 t α s| ≤ Real.exp A_s + (-A_s + 3 / 2) * Real.exp (2 * A_s) := by
  let bnd : ℝ → ℝ := fun s => Real.exp s + 2 * (-s + 1) * Real.exp (2 * s)
  let prim : ℝ → ℝ := fun s => Real.exp s + (-s + 3 / 2) * Real.exp (2 * s)
  have hprim_deriv : ∀ s : ℝ, HasDerivAt prim (bnd s) s := by
    intro s
    have h1 : HasDerivAt (fun x => Real.exp x) (Real.exp s) s := Real.hasDerivAt_exp s
    have h2 : HasDerivAt (fun x => -x + 3 / 2) (-1) s := ((hasDerivAt_id s).neg).add_const _
    have h3 : HasDerivAt (fun x => Real.exp (2 * x)) (Real.exp (2 * s) * (2 * 1)) s :=
      ((hasDerivAt_id s).const_mul 2).exp
    have hm := h1.add (h2.mul h3)
    have hval : Real.exp s + (-1 * Real.exp (2 * s) + (-s + 3 / 2) * (Real.exp (2 * s) * (2 * 1))) =
        bnd s := by dsimp only [bnd]; ring
    rwa [hval] at hm
  have hbnd_int : IntegrableOn bnd (Iic A_s) := by
    have h1 : IntegrableOn (fun s => Real.exp s) (Iic A_s) :=
      (integrableOn_exp_mul_Iic (a := (1 : ℝ)) (by norm_num) A_s).congr_fun
        (fun s _ => by simp) measurableSet_Iic
    have h2 : IntegrableOn (fun s => 20 * Real.exp s) (Iic A_s) := h1.const_mul 20
    refine (h1.add h2).mono' ((by dsimp only [bnd]; fun_prop : Continuous bnd).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
    have hs0 : s ≤ 0 := le_trans hs hA
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [bnd]; have := Real.exp_pos s; have := Real.exp_pos (2 * s); nlinarith)]
    dsimp only [bnd]; simp only [Pi.add_apply]
    have h1s : (-s + 1) * Real.exp s ≤ 2 := by
      have hneg := mul_exp_neg_le (c := 1) (by norm_num) (by linarith : 0 ≤ -s)
      have he1 : Real.exp s ≤ 1 := Real.exp_le_one_iff.mpr hs0
      simp only [one_mul, neg_neg, div_one] at hneg
      have : (-s) * Real.exp s ≤ 1 := hneg
      linarith
    have he2 : Real.exp (2 * s) = Real.exp s * Real.exp s := by rw [← Real.exp_add]; congr 1; ring
    rw [he2]
    nlinarith [Real.exp_pos s]
  have hprim_tend : Tendsto prim atBot (𝓝 0) := by
    have ht1 : Tendsto Real.exp atBot (𝓝 0) := Real.tendsto_exp_atBot
    have ht2 : Tendsto (fun s : ℝ => (-s + 3 / 2) * Real.exp (2 * s)) atBot (𝓝 0) := by
      have hne : Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) := by
        simpa [Real.exp_neg, div_eq_mul_inv] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have hneg_t : Tendsto (fun s : ℝ => (-s) * Real.exp s) atBot (𝓝 0) := by
        have hcomp := hne.comp tendsto_neg_atBot_atTop
        simpa [Function.comp_def] using hcomp
      have he2 : (fun s : ℝ => (-s + 3 / 2) * Real.exp (2 * s)) =
          (fun s : ℝ => ((-s) * Real.exp s) * Real.exp s + (3 / 2) * (Real.exp s * Real.exp s)) := by
        ext s; rw [show Real.exp (2 * s) = Real.exp s * Real.exp s by rw [← Real.exp_add]; congr 1; ring]; ring
      rw [he2]
      simpa using (hneg_t.mul ht1).add ((ht1.mul ht1).const_mul (3 / 2 : ℝ))
    simpa [prim] using ht1.add ht2
  have hint_val : ∫ s in Iic A_s, bnd s = prim A_s := by
    have h := integral_Iic_of_hasDerivAt_of_tendsto' (fun s _ => hprim_deriv s) hbnd_int hprim_tend
    simpa using h
  have hpt : ∀ s ∈ Iic A_s, |k6 t α s| ≤ bnd s := by
    intro s hs
    have hs0 : s ≤ 0 := le_trans hs hA
    have hr0 : 0 < Real.exp s := Real.exp_pos s
    have hr1 : Real.exp s ≤ 1 := Real.exp_le_one_iff.mpr hs0
    have hlog : Real.log (Real.exp s) = s := Real.log_exp s
    refine le_trans (Complex.abs_re_le_norm _) ?_
    dsimp only [K6, ΨRay, bnd]
    rw [norm_mul, norm_mul, show ‖Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ))‖ = 1 by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, norm_mul]
    have hE1 : ‖Complex.exp (-Complex.exp ((α : ℂ) * ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ))) +
        Complex.I * (t : ℂ) * Complex.exp ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ)))‖ ≤ 1 := by
      rw [← hlog, Complex.norm_exp, Complex.add_re, Complex.neg_re, re_cexp_mul_L hr0, re_I_mul_t_mul_cexp_L hr0]
      have hcos : 0 ≤ Real.cos (α * (Real.pi / 6)) :=
        Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [hα.1, Real.pi_pos], by nlinarith [hα.2, Real.pi_pos]⟩
      have hsin : 0 ≤ Real.sin (Real.pi / 6) := by rw [Real.sin_pi_div_six]; norm_num
      exact Real.exp_le_one_iff.mpr (by nlinarith [Real.rpow_pos_of_pos hr0 α, mul_nonneg ht hr0.le])
    have hW : ‖Complex.exp ((α : ℂ) * ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ)))‖ = (Real.exp s) ^ α := by
      simpa [hlog] using norm_cexp_mul_L (α := α) (θ := Real.pi / 6) hr0
    have hW_le : (Real.exp s) ^ α ≤ Real.exp s := by
      calc (Real.exp s) ^ α ≤ (Real.exp s) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hα.1.le
        _ = Real.exp s := Real.rpow_one _
    have hL : ‖(s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ)‖ ≤ -s + 1 := by
      have h := norm_add_le (s : ℂ) (Complex.I * ((Real.pi / 6 : ℝ) : ℂ))
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hs0, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, show |Real.pi / 6| = Real.pi / 6 from abs_of_pos (by positivity)] at h
      linarith [Real.pi_lt_four]
    have hαn : ‖(α : ℂ)‖ ≤ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hα.1])]; linarith [hα.2]
    have hP : ‖1 + (α : ℂ) * Complex.exp ((α : ℂ) * ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ))) *
        ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ))‖ ≤ 1 + 2 * (-s + 1) * Real.exp s := by
      have h1 := norm_add_le (1 : ℂ) ((α : ℂ) * Complex.exp ((α : ℂ) * ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ))) *
        ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ)))
      rw [norm_one, norm_mul, norm_mul, hW] at h1
      have h2 : (Real.exp s) ^ α * ‖(s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ)‖ ≤ Real.exp s * (-s + 1) :=
        mul_le_mul hW_le hL (norm_nonneg _) hr0.le
      have h3 := mul_le_mul hαn h2 (by positivity) (by norm_num)
      linarith
    have hprod := mul_le_mul hP hE1 (norm_nonneg _) (by have := Real.exp_pos s; nlinarith)
    have hprod2 := mul_le_mul_of_nonneg_right hprod hr0.le
    have he2 : Real.exp s * Real.exp s = Real.exp (2 * s) := by rw [← Real.exp_add]; congr 1; ring
    calc ‖1 + (α : ℂ) * Complex.exp ((α : ℂ) * ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ))) *
            ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ))‖ *
          ‖Complex.exp (-Complex.exp ((α : ℂ) * ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ))) +
            Complex.I * (t : ℂ) * Complex.exp ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ)))‖ *
          Real.exp s
        ≤ (1 + 2 * (-s + 1) * Real.exp s) * 1 * Real.exp s := hprod2
      _ = Real.exp s + 2 * (-s + 1) * (Real.exp s * Real.exp s) := by ring
      _ = Real.exp s + 2 * (-s + 1) * Real.exp (2 * s) := by rw [he2]
  change |∫ s in Iic A_s, k6 t α s| ≤ prim A_s
  rw [← hint_val, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hbnd_int ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
  rw [Real.norm_eq_abs]; exact hpt s hs

/-- Right `s`-tail bound: for `0 ≤ B_s` and `0 ≤ t₀ ≤ t`,
    `|∫_{(B_s, ∞)} k6| ≤ 2049 / (7/16 + t₀/2) * exp(-(7/16 + t₀/2) * exp(B_s))`. -/
lemma right_tail_k6_bound {t t₀ α B_s : ℝ} (ht0 : 0 ≤ t₀) (ht : t₀ ≤ t)
    (hα : α ∈ Ioo (1 : ℝ) 2) (hB : 0 ≤ B_s) :
    |∫ s in Ioi B_s, k6 t α s| ≤
      2049 / (7 / 16 + t₀ / 2) * Real.exp (-((7 / 16 + t₀ / 2) * Real.exp B_s)) := by
  set rate : ℝ := 7 / 16 + t₀ / 2
  have hrate : 0 < rate := by dsimp only [rate]; linarith
  let bnd : ℝ → ℝ := fun s => 2049 * Real.exp (-(rate * Real.exp s)) * Real.exp s
  let prim : ℝ → ℝ := fun s => -(2049 / rate) * Real.exp (-(rate * Real.exp s))
  have hprim_deriv : ∀ s : ℝ, HasDerivAt prim (bnd s) s := by
    intro s
    have h1 : HasDerivAt (fun x => -(rate * Real.exp x)) (-(rate * Real.exp s)) s :=
      ((Real.hasDerivAt_exp s).const_mul rate).neg
    have h2 := h1.exp.const_mul (-(2049 / rate))
    have hval : -(2049 / rate) * (Real.exp (-(rate * Real.exp s)) * -(rate * Real.exp s)) = bnd s := by
      dsimp only [bnd]; field_simp
    rwa [hval] at h2
  have hbnd_int : IntegrableOn bnd (Ioi B_s) := by
    have hdom := const_mul_exp_neg_integrableOn (c := rate / 2) (by positivity) (2049 * (2 / rate))
    have hsub : Ioi B_s ⊆ Ioi (0 : ℝ) := fun s hs => lt_of_le_of_lt hB hs
    refine (hdom.mono_set hsub).mono' ((by dsimp only [bnd]; fun_prop : Continuous bnd).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := lt_of_le_of_lt hB hs
    have hr0 : 0 < Real.exp s := Real.exp_pos s
    have hsr : s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [bnd]; positivity)]
    dsimp only [bnd]
    have hsp : Real.exp (-(rate * Real.exp s)) =
        Real.exp (-((rate / 2) * Real.exp s)) * Real.exp (-((rate / 2) * Real.exp s)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsp]
    have hm1 : Real.exp s * Real.exp (-((rate / 2) * Real.exp s)) ≤ 2 / rate := by
      have h := mul_exp_neg_le (c := rate / 2) (by positivity) hr0.le
      have : 1 / (rate / 2) = 2 / rate := by field_simp
      rwa [this] at h
    have hm2 : Real.exp (-((rate / 2) * Real.exp s)) ≤ Real.exp (-((rate / 2) * s)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hprod := mul_le_mul hm1 hm2 (Real.exp_pos _).le (by positivity)
    calc 2049 * (Real.exp (-((rate / 2) * Real.exp s)) * Real.exp (-((rate / 2) * Real.exp s))) * Real.exp s
        = 2049 * (Real.exp s * Real.exp (-((rate / 2) * Real.exp s)) * Real.exp (-((rate / 2) * Real.exp s))) := by ring
      _ ≤ 2049 * (2 / rate * Real.exp (-((rate / 2) * s))) := mul_le_mul_of_nonneg_left hprod (by norm_num)
      _ = 2049 * (2 / rate) * Real.exp (-((rate / 2) * s)) := by ring
  have hprim_tend : Tendsto prim atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => Real.exp (-(rate * Real.exp s))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_exp_atTop.const_mul_atTop hrate)
    simpa [prim] using h1.const_mul (-(2049 / rate))
  have hint_val : ∫ s in Ioi B_s, bnd s = -prim B_s := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ => hprim_deriv s) hbnd_int hprim_tend
    simpa using h
  have hpt : ∀ s ∈ Ioi B_s, |k6 t α s| ≤ bnd s := by
    intro s hs
    have hs0 : 0 < s := lt_of_le_of_lt hB hs
    have hr0 : 0 < Real.exp s := Real.exp_pos s
    have hr1 : 1 ≤ Real.exp s := Real.one_le_exp hs0.le
    have hlog : Real.log (Real.exp s) = s := Real.log_exp s
    refine le_trans (Complex.abs_re_le_norm _) ?_
    dsimp only [K6, ΨRay, bnd]
    rw [norm_mul, norm_mul, show ‖Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ))‖ = 1 by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, norm_mul]
    set r := Real.exp s
    have hW : ‖Complex.exp ((α : ℂ) * ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ)))‖ = r ^ α := by
      rw [← hlog]; exact norm_cexp_mul_L hr0
    have hL : ‖(s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ)‖ ≤ r := by
      have h := norm_add_le (s : ℂ) (Complex.I * ((Real.pi / 6 : ℝ) : ℂ))
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at h
      linarith [Real.add_one_le_exp s, Real.pi_lt_four]
    have hra_ge : r ≤ r ^ α := by
      calc r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
        _ ≤ r ^ α := Real.rpow_le_rpow_of_exponent_le hr1 hα.1.le
    have hE : ‖Complex.exp (-Complex.exp ((α : ℂ) * ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ))) +
        Complex.I * (t : ℂ) * Complex.exp ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ)))‖ ≤
        Real.exp (-(r ^ α / 2 + (t₀ / 2) * r)) := by
      rw [← hlog, Complex.norm_exp, Complex.add_re, Complex.neg_re, re_cexp_mul_L hr0, re_I_mul_t_mul_cexp_L hr0]
      have hcos : (1 / 2 : ℝ) ≤ Real.cos (α * (Real.pi / 6)) := by
        rw [← Real.cos_pi_div_three]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨by nlinarith [hα.1, Real.pi_pos], by nlinarith [hα.2, Real.pi_pos]⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ (by nlinarith [hα.2, Real.pi_pos])
      rw [Real.sin_pi_div_six]
      apply Real.exp_le_exp.mpr
      nlinarith [Real.rpow_pos_of_pos hr0 α, hr0]
    have hP : ‖1 + (α : ℂ) * Complex.exp ((α : ℂ) * ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ))) *
        ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ))‖ ≤ 1 + 2 * (r ^ α) ^ 2 := by
      have hαn : ‖(α : ℂ)‖ ≤ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hα.1])]; linarith [hα.2]
      calc ‖1 + (α : ℂ) * Complex.exp ((α : ℂ) * ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ))) *
              ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ))‖
          ≤ 1 + ‖(α : ℂ)‖ * (r ^ α * ‖(s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ)‖) := by
            have := norm_add_le (1 : ℂ) ((α : ℂ) * Complex.exp ((α : ℂ) * ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ))) *
              ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ)))
            rw [norm_one, norm_mul, norm_mul, hW] at this; linarith
        _ ≤ 1 + 2 * (r ^ α * r) := by
            have := mul_le_mul hαn (mul_le_mul_of_nonneg_left hL (Real.rpow_pos_of_pos hr0 α).le)
              (by positivity) (by norm_num)
            linarith
        _ ≤ 1 + 2 * (r ^ α) ^ 2 := by
            have : r ^ α * r ≤ r ^ α * r ^ α := mul_le_mul_of_nonneg_left hra_ge (Real.rpow_pos_of_pos hr0 α).le
            nlinarith
    have hy2 : (r ^ α) ^ 2 * Real.exp (-(r ^ α / 16)) ≤ 1024 := by
      have h1 := pow_mul_exp_neg_le (n := 2) (c := (1 : ℝ) / 16) (by norm_num) (Real.rpow_pos_of_pos hr0 α).le
      have heq1 : (1 : ℝ) / 16 * r ^ α = r ^ α / 16 := by ring
      have heq2 : ((2 : ℕ) : ℝ) / ((1 : ℝ) / 16) = 32 := by norm_num
      rw [heq1, heq2] at h1; norm_num at h1; exact h1
    have hsplitE : Real.exp (-(r ^ α / 2 + (t₀ / 2) * r)) =
        Real.exp (-(r ^ α / 16)) * Real.exp (-((7 / 16 : ℝ) * r ^ α + (t₀ / 2) * r)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hPE : (1 + 2 * (r ^ α) ^ 2) * Real.exp (-(r ^ α / 2 + (t₀ / 2) * r)) ≤
        2049 * Real.exp (-(rate * r)) := by
      rw [hsplitE, ← mul_assoc]
      have h1 : (1 + 2 * (r ^ α) ^ 2) * Real.exp (-(r ^ α / 16)) ≤ 2049 := by
        have he1 : Real.exp (-(r ^ α / 16)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Real.rpow_pos_of_pos hr0 α])
        linarith
      have h2 : Real.exp (-((7 / 16 : ℝ) * r ^ α + (t₀ / 2) * r)) ≤ Real.exp (-(rate * r)) :=
        Real.exp_le_exp.mpr (by dsimp only [rate]; linarith)
      exact mul_le_mul h1 h2 (Real.exp_pos _).le (by norm_num)
    exact mul_le_mul_of_nonneg_right (le_trans (mul_le_mul hP hE (norm_nonneg _) (by positivity)) hPE) hr0.le
  have hbound := norm_integral_le_of_norm_le hbnd_int (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs]; exact hpt s hs)
  rw [hint_val] at hbound
  simpa [prim, Real.norm_eq_abs] using hbound

/-- 10-line midpoint quadrature error bound: `|(∫_{s0}^{s1} f) - (s1 - s0) * f m| ≤ (s1 - s0)^3 / 24 * M`. -/
lemma midpoint_error_le {f f' f'' : ℝ → ℝ} {s₀ s₁ M : ℝ} (hs : s₀ ≤ s₁) (_hM : 0 ≤ M)
    (hf : ∀ s ∈ Icc s₀ s₁, HasDerivAt f (f' s) s)
    (hf' : ∀ s ∈ Icc s₀ s₁, HasDerivAt f' (f'' s) s)
    (hf''_cont : ContinuousOn f'' (Icc s₀ s₁))
    (hf''_le : ∀ s ∈ Icc s₀ s₁, |f'' s| ≤ M) :
    let m := (s₀ + s₁) / 2
    |(∫ s in Ioc s₀ s₁, f s) - (s₁ - s₀) * f m| ≤ (s₁ - s₀) ^ 3 / 24 * M := by
  intro m
  have hm_mem : m ∈ Icc s₀ s₁ := ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
  have hf'_cont : ContinuousOn f' (Icc s₀ s₁) := fun s h => (hf' s h).continuousAt.continuousWithinAt
  have hf_cont : ContinuousOn f (Icc s₀ s₁) := fun s h => (hf s h).continuousAt.continuousWithinAt
  let g : ℝ → ℝ := fun s => f s - f m - f' m * (s - m)
  -- Step 1: |f' u - f' m| ≤ M * |u - m| for u ∈ [s₀, s₁]
  have h1 : ∀ u ∈ Icc s₀ s₁, |f' u - f' m| ≤ M * |u - m| := by
    intro u hu
    have hsub : uIcc m u ⊆ Icc s₀ s₁ := uIcc_subset_Icc hm_mem hu
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hf' x (hsub hx)) (hf''_cont.mono hsub).intervalIntegrable
    rw [← hftc]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := m) (b := u) (C := M)
      (fun x hx => by
        rw [Real.norm_eq_abs]
        exact hf''_le x (hsub (uIoc_subset_uIcc hx)))
    simpa [Real.norm_eq_abs, mul_comm] using hle
  -- Step 2: |g s| ≤ M * (s - m)^2 / 2 for s ∈ [s₀, s₁]
  have h2 : ∀ s ∈ Icc s₀ s₁, |g s| ≤ M * (s - m) ^ 2 / 2 := by
    intro s hs_m
    have hsub : uIcc m s ⊆ Icc s₀ s₁ := uIcc_subset_Icc hm_mem hs_m
    have hg_d : ∀ u ∈ uIcc m s, HasDerivAt g (f' u - f' m) u := by
      intro u hu
      have hlin : HasDerivAt (fun x : ℝ => f' m * (x - m)) (f' m * 1) u :=
        ((hasDerivAt_id u).sub_const m).const_mul (f' m)
      have hsubd := ((hf u (hsub hu)).sub_const (f m)).sub hlin
      rw [mul_one] at hsubd
      exact hsubd
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_d
      ((hf'_cont.mono hsub).sub continuousOn_const).intervalIntegrable
    have hgm : g m = 0 := by simp [g]
    rw [hgm, sub_zero] at hftc
    rw [← hftc]
    by_cases hms : m ≤ s
    · have hle : |∫ u in m..s, (f' u - f' m)| ≤ ∫ u in m..s, M * (u - m) := by
        have h := intervalIntegral.norm_integral_le_of_norm_le hms
          (Eventually.of_forall fun u hu => by
            rw [Real.norm_eq_abs]
            have hmem : u ∈ Icc s₀ s₁ := hsub (uIcc_of_le hms ▸ Ioc_subset_Icc_self hu)
            simpa [abs_of_pos (sub_pos.mpr hu.1)] using h1 u hmem)
          (((continuous_id.sub continuous_const).const_mul M).intervalIntegrable (μ := volume) m s)
        simpa [Real.norm_eq_abs] using h
      have hval : ∫ u in m..s, M * (u - m) = M * (s - m) ^ 2 / 2 := by
        have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => M * (u - m) ^ 2 / 2)
          (f' := fun u => M * (u - m))
          (fun u _ => by
            have hd := ((((hasDerivAt_id u).sub_const m).pow 2).const_mul M).div_const 2
            dsimp only [id_eq] at hd
            have hv : M * ((2 : ℕ) * (u - m) ^ (2 - 1) * 1) / 2 = M * (u - m) := by norm_num; ring
            rwa [hv] at hd)
          (((continuous_id.sub continuous_const).const_mul M).intervalIntegrable m s)
        simpa using hft
      linarith
    · push Not at hms
      rw [intervalIntegral.integral_symm, abs_neg]
      have hle : |∫ u in s..m, (f' u - f' m)| ≤ ∫ u in s..m, M * (m - u) := by
        have h := intervalIntegral.norm_integral_le_of_norm_le hms.le
          (Eventually.of_forall fun u hu => by
            rw [Real.norm_eq_abs]
            have hmem : u ∈ Icc s₀ s₁ := hsub (uIcc_of_ge hms.le ▸ Ioc_subset_Icc_self hu)
            have habs : |u - m| = m - u := by rw [abs_of_nonpos (by linarith [hu.2])]; ring
            simpa [habs] using h1 u hmem)
          (((continuous_const.sub continuous_id).const_mul M).intervalIntegrable (μ := volume) s m)
        simpa [Real.norm_eq_abs] using h
      have hval : ∫ u in s..m, M * (m - u) = M * (s - m) ^ 2 / 2 := by
        have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => -(M * (m - u) ^ 2 / 2))
          (f' := fun u => M * (m - u))
          (fun u _ => by
            have hd := (((((hasDerivAt_id u).const_sub m).pow 2).const_mul M).div_const 2).neg
            dsimp only [id_eq] at hd
            have hv : -(M * ((2 : ℕ) * (m - u) ^ (2 - 1) * (-1)) / 2) = M * (m - u) := by norm_num; ring
            rwa [hv] at hd)
          (((continuous_const.sub continuous_id).const_mul M).intervalIntegrable s m)
        have : -(M * (m - m) ^ 2 / 2) - -(M * (m - s) ^ 2 / 2) = M * (s - m) ^ 2 / 2 := by ring
        linarith
      linarith
  -- Step 3: Integrate g over [s₀, s₁]
  rw [← intervalIntegral.integral_of_le hs]
  have hlin0 : ∫ s in s₀..s₁, f' m * (s - m) = 0 := by
    have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => f' m * (s - m) ^ 2 / 2)
      (f' := fun s => f' m * (s - m))
      (fun s _ => by
        have hd := ((((hasDerivAt_id s).sub_const m).pow 2).const_mul (f' m)).div_const 2
        dsimp only [id_eq] at hd
        have hv : f' m * ((2 : ℕ) * (s - m) ^ (2 - 1) * 1) / 2 = f' m * (s - m) := by norm_num; ring
        rwa [hv] at hd)
      (((continuous_id.sub continuous_const).const_mul (f' m)).intervalIntegrable s₀ s₁)
    have hsym : (s₁ - m) ^ 2 = (s₀ - m) ^ 2 := by dsimp only [m]; ring
    rw [hft, hsym, sub_self]
  have hconst : ∫ _ in s₀..s₁, f m = (s₁ - s₀) * f m := by simp
  have hdiff : (∫ s in s₀..s₁, f s) - (s₁ - s₀) * f m = ∫ s in s₀..s₁, g s := by
    have hif := (hf_cont.mono (by rw [uIcc_of_le hs])).intervalIntegrable (μ := volume)
    have hic := (continuousOn_const (c := f m)).intervalIntegrable (μ := volume) (a := s₀) (b := s₁)
    have hil : IntervalIntegrable (fun s => f' m * (s - m)) volume s₀ s₁ :=
      ((continuous_id.sub continuous_const).const_mul (f' m)).intervalIntegrable s₀ s₁
    dsimp only [g]
    rw [intervalIntegral.integral_sub (hif.sub hic) hil, intervalIntegral.integral_sub hif hic,
      hconst, hlin0, sub_zero]
  rw [hdiff]
  have hle : |∫ s in s₀..s₁, g s| ≤ ∫ s in s₀..s₁, M * (s - m) ^ 2 / 2 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le hs
      (Eventually.of_forall fun s hsm => by rw [Real.norm_eq_abs]; exact h2 s (Ioc_subset_Icc_self hsm))
      (((((continuous_id.sub continuous_const).pow 2).const_mul M).div_const 2).intervalIntegrable (μ := volume) s₀ s₁)
    simpa [Real.norm_eq_abs] using h
  have hval : ∫ s in s₀..s₁, M * (s - m) ^ 2 / 2 = (s₁ - s₀) ^ 3 / 24 * M := by
    have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => M * (s - m) ^ 3 / 6)
      (f' := fun s => M * (s - m) ^ 2 / 2)
      (fun s _ => by
        have hd := ((((hasDerivAt_id s).sub_const m).pow 3).const_mul M).div_const 6
        dsimp only [id_eq] at hd
        have hv : M * ((3 : ℕ) * (s - m) ^ (3 - 1) * 1) / 6 = M * (s - m) ^ 2 / 2 := by norm_num; ring
        rwa [hv] at hd)
      (((((continuous_id.sub continuous_const).pow 2).const_mul M).div_const 2).intervalIntegrable s₀ s₁)
    have hcalc : M * (s₁ - m) ^ 3 / 6 - M * (s₀ - m) ^ 3 / 6 = (s₁ - s₀) ^ 3 / 24 * M := by
      dsimp only [m]; ring
    linarith
  linarith

/-- Exact second derivative of `K6 t α s` and its uniform norm bound matching `segErrHi`. -/
noncomputable def K6' (t α s : ℝ) : ℂ :=
  let L : ℂ := (s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ)
  let W : ℂ := Complex.exp ((α : ℂ) * L)
  let Z : ℂ := Complex.I * (t : ℂ) * Complex.exp L
  let Q : ℂ := 1 + (α : ℂ) * W * L
  let DQ : ℂ := (α : ℂ) * W * ((α : ℂ) * L + 1)
  let M : ℂ := 1 - (α : ℂ) * W + Z
  (DQ + Q * M) * Complex.exp (-W + Z + L)

noncomputable def K6'' (t α s : ℝ) : ℂ :=
  let L : ℂ := (s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ)
  let W : ℂ := Complex.exp ((α : ℂ) * L)
  let Z : ℂ := Complex.I * (t : ℂ) * Complex.exp L
  let Q : ℂ := 1 + (α : ℂ) * W * L
  let DQ : ℂ := (α : ℂ) * W * ((α : ℂ) * L + 1)
  let D2Q : ℂ := (α : ℂ) * (α : ℂ) * W * ((α : ℂ) * L + 2)
  let M : ℂ := 1 - (α : ℂ) * W + Z
  let DM : ℂ := -((α : ℂ) * (α : ℂ) * W) + Z
  (D2Q + 2 * DQ * M + Q * (DM + M * M)) * Complex.exp (-W + Z + L)

lemma K6_eq_Q_mul_E (t α s : ℝ) :
    let L : ℂ := (s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ)
    let W : ℂ := Complex.exp ((α : ℂ) * L)
    let Z : ℂ := Complex.I * (t : ℂ) * Complex.exp L
    K6 t α s = (1 + (α : ℂ) * W * L) * Complex.exp (-W + Z + L) := by
  intro L W Z
  have heL : Complex.exp L = ((Real.exp s : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ)) := by
    dsimp only [L]; rw [Complex.exp_add, Complex.ofReal_exp]
  change (1 + (α : ℂ) * W * L) * Complex.exp (-W + Z) * Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ)) *
      ((Real.exp s : ℝ) : ℂ) = (1 + (α : ℂ) * W * L) * Complex.exp (-W + Z + L)
  rw [Complex.exp_add (-W + Z) L, heL]
  ring

lemma hasDerivAt_K6_and_K6' (t α s : ℝ) :
    HasDerivAt (K6 t α) (K6' t α s) s ∧ HasDerivAt (K6' t α) (K6'' t α s) s := by
  -- Helper derivatives of L, W, Z, E, Q, DQ, M in s!
  let Lf : ℝ → ℂ := fun x => (x : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ)
  let Wf : ℝ → ℂ := fun x => Complex.exp ((α : ℂ) * Lf x)
  let Zf : ℝ → ℂ := fun x => Complex.I * (t : ℂ) * Complex.exp (Lf x)
  let Ef : ℝ → ℂ := fun x => Complex.exp (-Wf x + Zf x + Lf x)
  let Qf : ℝ → ℂ := fun x => 1 + (α : ℂ) * Wf x * Lf x
  let DQf : ℝ → ℂ := fun x => (α : ℂ) * Wf x * ((α : ℂ) * Lf x + 1)
  let Mf : ℝ → ℂ := fun x => 1 - (α : ℂ) * Wf x + Zf x
  have hL : HasDerivAt Lf 1 s := Complex.ofRealCLM.hasDerivAt.add_const _
  have hW : HasDerivAt Wf ((α : ℂ) * Wf s) s := by
    have h1 : HasDerivAt (fun x : ℝ => (α : ℂ) * Lf x) ((α : ℂ) * 1) s := hL.const_mul (α : ℂ)
    have h2 := ((Complex.hasDerivAt_exp ((α : ℂ) * Lf s)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s h1
    simpa [Function.comp_def, Wf, mul_comm] using h2
  have hZ : HasDerivAt Zf (Zf s) s := by
    have h1 := ((Complex.hasDerivAt_exp (Lf s)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hL
    have h2 := h1.const_mul (Complex.I * (t : ℂ))
    simpa [Function.comp_def, Zf] using h2
  have hE : HasDerivAt Ef (Mf s * Ef s) s := by
    have harg : HasDerivAt (fun x => -Wf x + Zf x + Lf x) (-(α : ℂ) * Wf s + Zf s + 1) s := by
      have h1 := (hW.neg.add hZ).add hL
      have hv : -((α : ℂ) * Wf s) + Zf s + 1 = -(α : ℂ) * Wf s + Zf s + 1 := by ring
      rwa [hv] at h1
    have h1 := ((Complex.hasDerivAt_exp (-Wf s + Zf s + Lf s)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s harg
    simp only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at h1
    have hval : (-(α : ℂ) * Wf s + Zf s + 1) * Complex.exp (-Wf s + Zf s + Lf s) = Mf s * Ef s := by
      dsimp only [Mf, Ef]; ring
    rwa [hval] at h1
  have hQ : HasDerivAt Qf (DQf s) s := by
    have h1 := ((hW.const_mul (α : ℂ)).mul hL).const_add 1
    have hval : (α : ℂ) * ((α : ℂ) * Wf s) * Lf s + (α : ℂ) * Wf s * 1 = DQf s := by
      dsimp only [DQf]; ring
    rwa [hval] at h1
  have hDQ : HasDerivAt DQf ((α : ℂ) * (α : ℂ) * Wf s * ((α : ℂ) * Lf s + 2)) s := by
    have h1 := (hW.const_mul (α : ℂ)).mul ((hL.const_mul (α : ℂ)).add_const 1)
    have hval : (α : ℂ) * ((α : ℂ) * Wf s) * ((α : ℂ) * Lf s + 1) +
        (α : ℂ) * Wf s * ((α : ℂ) * 1) = (α : ℂ) * (α : ℂ) * Wf s * ((α : ℂ) * Lf s + 2) := by ring
    rwa [hval] at h1
  have hM : HasDerivAt Mf (-((α : ℂ) * (α : ℂ) * Wf s) + Zf s) s := by
    have h1 := ((hW.const_mul (α : ℂ)).const_sub 1).add hZ
    have hval : -((α : ℂ) * ((α : ℂ) * Wf s)) + Zf s = -((α : ℂ) * (α : ℂ) * Wf s) + Zf s := by ring
    rwa [hval] at h1
  constructor
  · have heq : K6 t α = fun x => Qf x * Ef x := funext fun x => K6_eq_Q_mul_E t α x
    rw [heq]
    have hm := hQ.mul hE
    have hval : DQf s * Ef s + Qf s * (Mf s * Ef s) = K6' t α s := by
      dsimp only [K6', Qf, DQf, Mf, Ef, Wf, Zf, Lf]; ring
    rwa [hval] at hm
  · have heq : K6' t α = fun x => (DQf x + Qf x * Mf x) * Ef x := rfl
    rw [heq]
    have hm := (hDQ.add (hQ.mul hM)).mul hE
    dsimp only [Pi.add_apply, Pi.mul_apply] at hm
    have hval : ((α : ℂ) * (α : ℂ) * Wf s * ((α : ℂ) * Lf s + 2) +
        (DQf s * Mf s + Qf s * (-((α : ℂ) * (α : ℂ) * Wf s) + Zf s))) * Ef s +
        (DQf s + Qf s * Mf s) * (Mf s * Ef s) = K6'' t α s := by
      dsimp only [K6'', Qf, DQf, Mf, Ef, Wf, Zf, Lf]; ring
    rwa [hval] at hm

/-- Exact factorization of `k6 t α s = A1(α, s) * B1(t, s) - A2(α, s) * B2(t, s)`. -/
noncomputable def A6c (α s : ℝ) : ℂ :=
  let r := Real.exp s
  let ra := Real.exp (α * s)
  let u := ra * Real.cos (α * (Real.pi / 6))
  let v := ra * Real.sin (α * (Real.pi / 6))
  let w1 := 1 + α * (u * s - v * (Real.pi / 6))
  let w2 := α * (u * (Real.pi / 6) + v * s)
  let p1 := w1 * Real.cos v + w2 * Real.sin v
  let p2 := w2 * Real.cos v - w1 * Real.sin v
  let q1 := (Real.sqrt 3 / 2) * p1 - p2 / 2
  let q2 := p1 / 2 + (Real.sqrt 3 / 2) * p2
  ((r * Real.exp (-u) * q1 : ℝ) : ℂ) + ((r * Real.exp (-u) * q2 : ℝ) : ℂ) * Complex.I

noncomputable def B6c (t s : ℝ) : ℂ :=
  let tr := t * Real.exp s
  let eb := Real.exp (-(tr / 2))
  ((eb * Real.cos (tr * (Real.sqrt 3 / 2)) : ℝ) : ℂ) +
    ((eb * Real.sin (tr * (Real.sqrt 3 / 2)) : ℝ) : ℂ) * Complex.I

lemma k6_eq_factorized (t α s : ℝ) :
    k6 t α s = (A6c α s).re * (B6c t s).re - (A6c α s).im * (B6c t s).im := by
  have hmul_re : (A6c α s).re * (B6c t s).re - (A6c α s).im * (B6c t s).im = (A6c α s * B6c t s).re :=
    (Complex.mul_re _ _).symm
  rw [hmul_re]
  dsimp only [k6]
  congr 1
  -- Show K6 t α s = A6c α s * B6c t s!
  have hr0 : 0 < Real.exp s := Real.exp_pos s
  have hlog : Real.log (Real.exp s) = s := Real.log_exp s
  set r := Real.exp s
  set ra := Real.exp (α * s)
  set u := ra * Real.cos (α * (Real.pi / 6))
  set v := ra * Real.sin (α * (Real.pi / 6))
  have hW : Complex.exp ((α : ℂ) * ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ))) =
      (u : ℂ) + (v : ℂ) * Complex.I := by
    rw [mul_add, Complex.exp_add, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
      show (α : ℂ) * (Complex.I * ((Real.pi / 6 : ℝ) : ℂ)) = ((α * (Real.pi / 6) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    dsimp only [u, v, ra]; push_cast; ring
  have hexp6 : Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ)) =
      ((Real.sqrt 3 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_six, Real.sin_pi_div_six]
  have hB : Complex.exp (Complex.I * (t : ℂ) * Complex.exp ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ))) =
      B6c t s := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, hexp6]
    have harg : Complex.I * (t : ℂ) * ((r : ℂ) * (((Real.sqrt 3 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I)) =
        ((-(t * r / 2) : ℝ) : ℂ) + ((t * r * (Real.sqrt 3 / 2) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring_nf; simp [Complex.I_sq]; ring
    rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    dsimp only [B6c, r]; push_cast; ring
  have heW : Complex.exp (-((u : ℂ) + (v : ℂ) * Complex.I)) =
      ((Real.exp (-u) : ℝ) : ℂ) * (((Real.cos v : ℝ) : ℂ) - ((Real.sin v : ℝ) : ℂ) * Complex.I) := by
    have hneg : -((u : ℂ) + (v : ℂ) * Complex.I) = ((-u : ℝ) : ℂ) + ((-v : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hneg, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  dsimp only [K6, ΨRay]
  rw [Complex.exp_add, hB, hW, heW, hexp6]
  dsimp only [A6c, r, ra, u, v]
  apply Complex.ext <;>
    (simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring)

/-! ### Section 4B: Verified Offset-`Nat` Interval Arithmetic Engine (`S = 2^26`, `B = 2^70`) -/

def S : Nat := 67108864
def B : Nat := 1180591620717411303424
def LN2_LO : Nat := 46516318
def LN2_HI : Nat := 46516320
def PI_LO  : Nat := 210828670
def PI_HI  : Nat := 210828738
def PI2_LO : Nat := 105414335
def PI2_HI : Nat := 105414369
def PI2_MID : Nat := 105414352
def PI4_MID : Nat := 52707176
def TH_LO  : Nat := 35138111
def TH_HI  : Nat := 35138123
def CTH_LO : Nat := 58117980
def CTH_HI : Nat := 58117988
def LN10_LO : Nat := 154523819

lemma S_pos : (0 : ℝ) < (S : ℝ) := by norm_num [S]
lemma B_pos : (0 : ℝ) < (B : ℝ) := by norm_num [B]
lemma S_lt_B : S < B := by decide +kernel
lemma S_nat_pos : 0 < S := by decide +kernel
lemma B_nat_pos : 0 < B := by decide +kernel

private lemma nat_div_S_nonneg (n : Nat) : (0 : ℝ) ≤ (n : ℝ) / (S : ℝ) :=
  div_nonneg (Nat.cast_nonneg n) S_pos.le

private lemma nat_div_S_pos {n : Nat} (hn : 0 < n) : (0 : ℝ) < (n : ℝ) / (S : ℝ) :=
  div_pos (Nat.cast_pos.mpr hn) S_pos

lemma ln2_bounds : (LN2_LO : ℝ) / S ≤ Real.log 2 ∧ Real.log 2 ≤ (LN2_HI : ℝ) / S := by
  have hlo := Real.log_two_gt_d9
  have hhi := Real.log_two_lt_d9
  constructor <;> (norm_num [LN2_LO, LN2_HI, S]; linarith)

lemma pi_bounds : (PI_LO : ℝ) / S ≤ Real.pi ∧ Real.pi ≤ (PI_HI : ℝ) / S := by
  have hlo := Real.pi_gt_d6
  have hhi := Real.pi_lt_d6
  constructor <;> (norm_num [PI_LO, PI_HI, S]; linarith)

lemma pi2_bounds : (PI2_LO : ℝ) / S ≤ Real.pi / 2 ∧ Real.pi / 2 ≤ (PI2_HI : ℝ) / S := by
  have ⟨h1, h2⟩ := pi_bounds
  norm_num [PI_LO, PI_HI, PI2_LO, PI2_HI, S] at h1 h2 ⊢
  constructor <;> linarith

lemma pi2_mid_err : |(PI2_MID : ℝ) / S - Real.pi / 2| ≤ 17 / (S : ℝ) := by
  have ⟨h1, h2⟩ := pi2_bounds
  rw [abs_le]
  norm_num [PI2_LO, PI2_HI, PI2_MID, S] at h1 h2 ⊢
  constructor <;> linarith

lemma th_bounds : (TH_LO : ℝ) / S ≤ Real.pi / 6 ∧ Real.pi / 6 ≤ (TH_HI : ℝ) / S := by
  have ⟨h1, h2⟩ := pi_bounds
  norm_num [PI_LO, PI_HI, TH_LO, TH_HI, S] at h1 h2 ⊢
  constructor <;> linarith

lemma cth_bounds : (CTH_LO : ℝ) / S ≤ Real.sqrt 3 / 2 ∧ Real.sqrt 3 / 2 ≤ (CTH_HI : ℝ) / S := by
  constructor
  · have h : ((CTH_LO : ℝ) / S * 2) ^ 2 ≤ 3 := by norm_num [CTH_LO, S]
    have hs : (CTH_LO : ℝ) / S * 2 ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le h
    linarith
  · have h : (3 : ℝ) ≤ ((CTH_HI : ℝ) / S * 2) ^ 2 := by norm_num [CTH_HI, S]
    have hs : Real.sqrt 3 ≤ (CTH_HI : ℝ) / S * 2 :=
      (Real.sqrt_le_iff).mpr ⟨by norm_num [CTH_HI, S], h⟩
    linarith

def oAdd (a b : Nat) : Nat := a + b - B
def oSub (a b : Nat) : Nat := a + B - b
def oNeg (a : Nat) : Nat := 2 * B - a
def oMin (a b : Nat) : Nat := if Nat.ble a b then a else b
def oMax (a b : Nat) : Nat := if Nat.ble a b then b else a
def oAbs (s : Nat) : Nat := if Nat.ble B s then s - B else B - s
def pMulLo (x y : Nat) : Nat := (x * y) / S
def pMulHi (x y : Nat) : Nat := (x * y + S - 1) / S

structure Iv where
  lo : Nat
  hi : Nat

noncomputable def toReal (n : Nat) : ℝ := ((n : ℝ) - (B : ℝ)) / (S : ℝ)

def InIv (x : ℝ) (iv : Iv) : Prop :=
  toReal iv.lo ≤ x ∧ x ≤ toReal iv.hi

def InIvB (x : ℝ) (iv : Iv) (M : Nat) : Prop :=
  B - M ≤ iv.lo ∧ iv.hi ≤ B + M ∧ InIv x iv

lemma InIvB.mono {x : ℝ} {iv : Iv} {M₁ M₂ : Nat} (hM : M₁ ≤ M₂) (h : InIvB x iv M₁) :
    InIvB x iv M₂ :=
  ⟨le_trans (Nat.sub_le_sub_left hM B) h.1, le_trans h.2.1 (Nat.add_le_add_left hM B), h.2.2⟩

lemma InIv.lo_le_hi {x : ℝ} {iv : Iv} (h : InIv x iv) : iv.lo ≤ iv.hi := by
  have h1 : toReal iv.lo ≤ toReal iv.hi := le_trans h.1 h.2
  dsimp only [toReal] at h1
  have h2 : (iv.lo : ℝ) ≤ (iv.hi : ℝ) := by
    have := (div_le_div_iff_of_pos_right S_pos).mp h1
    linarith
  exact_mod_cast h2

lemma toReal_mono {a b : Nat} (h : a ≤ b) : toReal a ≤ toReal b := by
  dsimp only [toReal]
  have hab : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
  exact (div_le_div_iff_of_pos_right S_pos).mpr (by linarith)

lemma toReal_B_add (k : Nat) : toReal (B + k) = (k : ℝ) / (S : ℝ) := by
  dsimp only [toReal]; push_cast; ring

lemma toReal_B_sub {k : Nat} (hk : k ≤ B) : toReal (B - k) = -((k : ℝ) / (S : ℝ)) := by
  dsimp only [toReal]; rw [Nat.cast_sub hk]; ring

lemma ble_of_le {a b : Nat} (h : a ≤ b) : Nat.ble a b = true := Nat.ble_eq.mpr h

lemma ble_of_not_le {a b : Nat} (h : ¬ a ≤ b) : Nat.ble a b = false := by
  cases hb : Nat.ble a b
  · rfl
  · exact absurd (Nat.ble_eq.mp hb) h

lemma toReal_B_sub_ge (k : Nat) : -((k : ℝ) / (S : ℝ)) ≤ toReal (B - k) := by
  dsimp only [toReal]
  by_cases hk : k ≤ B
  · rw [Nat.cast_sub hk, show ((B : ℝ) - (k : ℝ) - (B : ℝ)) / S = -((k : ℝ) / S) by ring]
  · have h0 : B - k = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hk)
    rw [h0]; simp only [Nat.cast_zero, zero_sub]
    have hBk : (B : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_of_not_ge hk
    rw [neg_div, neg_le_neg_iff]
    exact (div_le_div_iff_of_pos_right S_pos).mpr hBk

lemma nat_div_le_real (a b : Nat) (hb : 0 < b) : ((a / b : Nat) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

lemma real_div_lt_nat_div_add_one (a b : Nat) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) < ((a / b : Nat) : ℝ) + 1 := by
  rw [div_lt_iff₀ (by exact_mod_cast hb)]
  have h1 : a < (a / b + 1) * b := by
    have hdm := Nat.div_add_mod a b
    have hlt := Nat.mod_lt a hb
    nlinarith
  exact_mod_cast h1

lemma real_div_le_ceil (a b : Nat) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : Nat) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have h1 : a ≤ ((a + b - 1) / b) * b := by
    have hdm := Nat.div_add_mod (a + b - 1) b
    rw [Nat.mul_comm] at hdm
    have hlt := Nat.mod_lt (a + b - 1) hb
    omega
  exact_mod_cast h1

lemma pMulLo_le (x y : Nat) :
    ((pMulLo x y : Nat) : ℝ) / (S : ℝ) ≤ ((x : ℝ) / S) * ((y : ℝ) / S) := by
  have hS := S_pos
  have h1 : ((pMulLo x y : Nat) : ℝ) ≤ ((x * y : Nat) : ℝ) / S := nat_div_le_real (x * y) S (by decide)
  rw [div_le_iff₀ hS]
  push_cast at h1 ⊢
  calc ((pMulLo x y : Nat) : ℝ) ≤ (x : ℝ) * (y : ℝ) / (S : ℝ) := h1
    _ = ((x : ℝ) / S) * ((y : ℝ) / S) * S := by field_simp

lemma le_pMulHi (x y : Nat) :
    ((x : ℝ) / S) * ((y : ℝ) / S) ≤ ((pMulHi x y : Nat) : ℝ) / (S : ℝ) := by
  have hS := S_pos
  have h1 : ((x * y : Nat) : ℝ) / S ≤ ((pMulHi x y : Nat) : ℝ) :=
    real_div_le_ceil (x * y) S (by decide)
  rw [le_div_iff₀ hS]
  push_cast at h1 ⊢
  calc ((x : ℝ) / S) * ((y : ℝ) / S) * S = (x : ℝ) * (y : ℝ) / (S : ℝ) := by field_simp
    _ ≤ ((pMulHi x y : Nat) : ℝ) := h1

lemma pMulHi_mono {x₁ x₂ y₁ y₂ : Nat} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    pMulHi x₁ y₁ ≤ pMulHi x₂ y₂ := by
  dsimp only [pMulHi]
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul hx hy) S) 1)

lemma pMulLo_le_pMulHi (x y : Nat) : pMulLo x y ≤ pMulHi x y := by
  dsimp only [pMulLo, pMulHi]
  have hS1 : 1 ≤ S := by decide
  exact Nat.div_le_div_right (by omega)

lemma oMin_eq_min (a b : Nat) : oMin a b = min a b := by
  dsimp only [oMin]
  by_cases h : a ≤ b
  · rw [ble_of_le h, if_pos rfl, min_eq_left h]
  · have hlt : b < a := Nat.lt_of_not_le h
    rw [ble_of_not_le h, if_neg (by decide), min_eq_right hlt.le]

lemma oMax_eq_max (a b : Nat) : oMax a b = max a b := by
  dsimp only [oMax]
  by_cases h : a ≤ b
  · rw [ble_of_le h, if_pos rfl, max_eq_right h]
  · have hlt : b < a := Nat.lt_of_not_le h
    rw [ble_of_not_le h, if_neg (by decide), max_eq_left hlt.le]

def iAdd (x y : Iv) : Iv := ⟨oAdd x.lo y.lo, oAdd x.hi y.hi⟩
def iSub (x y : Iv) : Iv := ⟨oSub x.lo y.hi, oSub x.hi y.lo⟩
def iNeg (x : Iv) : Iv := ⟨oNeg x.hi, oNeg x.lo⟩
def iPosMul (x y : Iv) : Iv :=
  ⟨B + pMulLo (x.lo - B) (y.lo - B), B + pMulHi (x.hi - B) (y.hi - B)⟩

def iPosLMul (x y : Iv) : Iv :=
  let lo := if Nat.ble B y.lo then B + pMulLo (x.lo - B) (y.lo - B)
            else B - pMulHi (x.hi - B) (B - y.lo)
  let hi := if Nat.ble B y.hi then B + pMulHi (x.hi - B) (y.hi - B)
            else B - pMulLo (x.lo - B) (B - y.hi)
  ⟨lo, hi⟩

def iPosPtMul (x : Iv) (s : Nat) : Iv :=
  if Nat.ble B s then
    let p := s - B
    ⟨B + pMulLo (x.lo - B) p, B + pMulHi (x.hi - B) p⟩
  else
    let n := B - s
    ⟨B - pMulHi (x.hi - B) n, B - pMulLo (x.lo - B) n⟩

def iHalf (x : Iv) : Iv :=
  let lo := if Nat.ble B x.lo then B + (x.lo - B) / 2 else B - (B - x.lo + 1) / 2
  let hi := if Nat.ble B x.hi then B + (x.hi - B + 1) / 2 else B - (B - x.hi) / 2
  ⟨lo, hi⟩

def iMul (x y : Iv) : Iv :=
  if Nat.ble B x.lo then iPosLMul x y
  else if Nat.ble x.hi B then iNeg (iPosLMul ⟨2 * B - x.hi, 2 * B - x.lo⟩ y)
  else if Nat.ble B y.lo then iPosLMul y x
  else if Nat.ble y.hi B then iNeg (iPosLMul ⟨2 * B - y.hi, 2 * B - y.lo⟩ x)
  else
    let xlo := B - x.lo; let xhi := x.hi - B
    let ylo := B - y.lo; let yhi := y.hi - B
    ⟨B - oMax (pMulHi xlo yhi) (pMulHi xhi ylo),
     B + oMax (pMulHi xlo ylo) (pMulHi xhi yhi)⟩

lemma iAdd_sound {x y : ℝ} {ix iy : Iv} {Mx My : Nat}
    (hx : InIvB x ix Mx) (hy : InIvB y iy My) (hM : Mx + My ≤ B) :
    InIvB (x + y) (iAdd ix iy) (Mx + My) := by
  obtain ⟨hx_lo, hx_hi, hx_in⟩ := hx
  obtain ⟨hy_lo, hy_hi, hy_in⟩ := hy
  have hxlh := hx_in.lo_le_hi; have hylh := hy_in.lo_le_hi
  have hlo : B ≤ ix.lo + iy.lo := by omega
  have hhi : B ≤ ix.hi + iy.hi := by omega
  refine ⟨by dsimp [iAdd, oAdd]; omega, by dsimp [iAdd, oAdd]; omega, ?_, ?_⟩
  · dsimp only [iAdd, oAdd, toReal]
    rw [Nat.cast_sub hlo]; push_cast
    have hx1 := hx_in.1; have hy1 := hy_in.1; dsimp only [toReal] at hx1 hy1
    have hS := S_pos
    rw [div_le_iff₀ hS] at hx1 hy1 ⊢; linarith
  · dsimp only [iAdd, oAdd, toReal]
    rw [Nat.cast_sub hhi]; push_cast
    have hx2 := hx_in.2; have hy2 := hy_in.2; dsimp only [toReal] at hx2 hy2
    have hS := S_pos
    rw [le_div_iff₀ hS] at hx2 hy2 ⊢; linarith

lemma iSub_sound {x y : ℝ} {ix iy : Iv} {Mx My : Nat}
    (hx : InIvB x ix Mx) (hy : InIvB y iy My) (hM : Mx + My ≤ B) :
    InIvB (x - y) (iSub ix iy) (Mx + My) := by
  obtain ⟨hx_lo, hx_hi, hx_in⟩ := hx
  obtain ⟨hy_lo, hy_hi, hy_in⟩ := hy
  have hxlh := hx_in.lo_le_hi; have hylh := hy_in.lo_le_hi
  have hlo : iy.hi ≤ ix.lo + B := by omega
  have hhi : iy.lo ≤ ix.hi + B := by omega
  refine ⟨by dsimp [iSub, oSub]; omega, by dsimp [iSub, oSub]; omega, ?_, ?_⟩
  · dsimp only [iSub, oSub, toReal]
    rw [Nat.cast_sub hlo]; push_cast
    have hx1 := hx_in.1; have hy2 := hy_in.2; dsimp only [toReal] at hx1 hy2
    have hS := S_pos
    rw [div_le_iff₀ hS] at hx1 ⊢; rw [le_div_iff₀ hS] at hy2; linarith
  · dsimp only [iSub, oSub, toReal]
    rw [Nat.cast_sub hhi]; push_cast
    have hx2 := hx_in.2; have hy1 := hy_in.1; dsimp only [toReal] at hx2 hy1
    have hS := S_pos
    rw [le_div_iff₀ hS] at hx2 ⊢; rw [div_le_iff₀ hS] at hy1; linarith

lemma iNeg_sound {x : ℝ} {ix : Iv} {Mx : Nat}
    (hx : InIvB x ix Mx) (hM : Mx ≤ B) :
    InIvB (-x) (iNeg ix) Mx := by
  obtain ⟨hx_lo, hx_hi, hx_in⟩ := hx
  have hxlh := hx_in.lo_le_hi
  have hhi : ix.hi ≤ 2 * B := by omega
  have hlo : ix.lo ≤ 2 * B := le_trans hxlh hhi
  refine ⟨by dsimp [iNeg, oNeg]; omega, by dsimp [iNeg, oNeg]; omega, ?_, ?_⟩
  · dsimp only [iNeg, oNeg, toReal]
    rw [Nat.cast_sub hhi]; push_cast
    have hx2 := hx_in.2; dsimp only [toReal] at hx2
    have hS := S_pos; rw [div_le_iff₀ hS]; rw [le_div_iff₀ hS] at hx2; linarith
  · dsimp only [iNeg, oNeg, toReal]
    rw [Nat.cast_sub hlo]; push_cast
    have hx1 := hx_in.1; dsimp only [toReal] at hx1
    have hS := S_pos; rw [le_div_iff₀ hS]; rw [div_le_iff₀ hS] at hx1; linarith

lemma iPosMul_sound {x y : ℝ} {ix iy : Iv} {Mx My : Nat}
    (hx : InIvB x ix Mx) (hy : InIvB y iy My) (hx0 : B ≤ ix.lo) (hy0 : B ≤ iy.lo) :
    InIvB (x * y) (iPosMul ix iy) (pMulHi Mx My) := by
  obtain ⟨hx_lo, hx_hi, hx_in⟩ := hx
  obtain ⟨hy_lo, hy_hi, hy_in⟩ := hy
  have hxlh := hx_in.lo_le_hi; have hylh := hy_in.lo_le_hi
  have hxb : ix.hi - B ≤ Mx := by omega
  have hyb : iy.hi - B ≤ My := by omega
  have hxl : ((ix.lo - B : Nat) : ℝ) / S ≤ x := by
    have h := hx_in.1; rwa [show ix.lo = B + (ix.lo - B) by omega, toReal_B_add] at h
  have hxh : x ≤ ((ix.hi - B : Nat) : ℝ) / S := by
    have h := hx_in.2; rwa [show ix.hi = B + (ix.hi - B) by omega, toReal_B_add] at h
  have hyl : ((iy.lo - B : Nat) : ℝ) / S ≤ y := by
    have h := hy_in.1; rwa [show iy.lo = B + (iy.lo - B) by omega, toReal_B_add] at h
  have hyh : y ≤ ((iy.hi - B : Nat) : ℝ) / S := by
    have h := hy_in.2; rwa [show iy.hi = B + (iy.hi - B) by omega, toReal_B_add] at h
  have hx_nn : 0 ≤ x := le_trans (div_nonneg (Nat.cast_nonneg _) S_pos.le) hxl
  have hy_nn : 0 ≤ y := le_trans (div_nonneg (Nat.cast_nonneg _) S_pos.le) hyl
  refine ⟨by dsimp [iPosMul]; omega,
    by dsimp [iPosMul]; exact Nat.add_le_add_left (pMulHi_mono hxb hyb) B, ?_, ?_⟩
  · dsimp only [iPosMul]; rw [toReal_B_add]
    exact le_trans (pMulLo_le _ _) (mul_le_mul hxl hyl (div_nonneg (Nat.cast_nonneg _) S_pos.le) hx_nn)
  · dsimp only [iPosMul]; rw [toReal_B_add]
    exact le_trans (mul_le_mul hxh hyh hy_nn (div_nonneg (Nat.cast_nonneg _) S_pos.le)) (le_pMulHi _ _)

lemma iPosLMul_sound {x y : ℝ} {ix iy : Iv} {Mx My : Nat}
    (hx : InIvB x ix Mx) (hy : InIvB y iy My) (hx0 : B ≤ ix.lo)
    (hMy : My ≤ B) (hP : pMulHi Mx My ≤ B) :
    InIvB (x * y) (iPosLMul ix iy) (pMulHi Mx My) := by
  obtain ⟨hx_lo, hx_hi, hx_in⟩ := hx
  obtain ⟨hy_lo, hy_hi, hy_in⟩ := hy
  have hxlh := hx_in.lo_le_hi; have hylh := hy_in.lo_le_hi
  have hxb : ix.hi - B ≤ Mx := by omega
  have hyb_hi : iy.hi - B ≤ My := by omega
  have hyb_lo : B - iy.lo ≤ My := by omega
  have hxl : ((ix.lo - B : Nat) : ℝ) / S ≤ x := by
    have h := hx_in.1; rwa [show ix.lo = B + (ix.lo - B) by omega, toReal_B_add] at h
  have hxh : x ≤ ((ix.hi - B : Nat) : ℝ) / S := by
    have h := hx_in.2; rwa [show ix.hi = B + (ix.hi - B) by omega, toReal_B_add] at h
  have hx_nn : 0 ≤ x := le_trans (div_nonneg (Nat.cast_nonneg _) S_pos.le) hxl
  dsimp only [iPosLMul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h1 : B ≤ iy.lo
    · simp only [ble_of_le h1, ↓reduceIte]; omega
    · simp only [ble_of_not_le h1, Bool.false_eq_true, ↓reduceIte]
      have := pMulHi_mono hxb hyb_lo; omega
  · by_cases h2 : B ≤ iy.hi
    · simp only [ble_of_le h2, ↓reduceIte]
      exact Nat.add_le_add_left (pMulHi_mono hxb hyb_hi) B
    · simp only [ble_of_not_le h2, Bool.false_eq_true, ↓reduceIte]; omega
  · by_cases h1 : B ≤ iy.lo
    · simp only [ble_of_le h1, ↓reduceIte]
      rw [toReal_B_add]
      have hyl : ((iy.lo - B : Nat) : ℝ) / S ≤ y := by
        have h := hy_in.1; rwa [show iy.lo = B + (iy.lo - B) by omega, toReal_B_add] at h
      exact le_trans (pMulLo_le _ _) (mul_le_mul hxl hyl (div_nonneg (Nat.cast_nonneg _) S_pos.le) hx_nn)
    · simp only [ble_of_not_le h1, Bool.false_eq_true, ↓reduceIte]
      have hle : pMulHi (ix.hi - B) (B - iy.lo) ≤ B := le_trans (pMulHi_mono hxb hyb_lo) hP
      rw [toReal_B_sub hle]
      have hyl : -(((B - iy.lo : Nat) : ℝ) / S) ≤ y := by
        have h := hy_in.1
        rwa [show iy.lo = B - (B - iy.lo) by omega, toReal_B_sub (by omega)] at h
      have hmul : -((((ix.hi - B : Nat) : ℝ) / S) * (((B - iy.lo : Nat) : ℝ) / S)) ≤ x * y := by
        have hneg : x * (-y) ≤ (((ix.hi - B : Nat) : ℝ) / S) * (((B - iy.lo : Nat) : ℝ) / S) := by
          by_cases hy0 : 0 ≤ y
          · have : x * (-y) ≤ 0 := by nlinarith
            exact le_trans this (mul_nonneg (div_nonneg (Nat.cast_nonneg _) S_pos.le) (div_nonneg (Nat.cast_nonneg _) S_pos.le))
          · exact mul_le_mul hxh (by linarith) (by linarith) (div_nonneg (Nat.cast_nonneg _) S_pos.le)
        linarith
      have hph := le_pMulHi (ix.hi - B) (B - iy.lo)
      linarith
  · by_cases h2 : B ≤ iy.hi
    · simp only [ble_of_le h2, ↓reduceIte]
      rw [toReal_B_add]
      have hyh : y ≤ ((iy.hi - B : Nat) : ℝ) / S := by
        have h := hy_in.2; rwa [show iy.hi = B + (iy.hi - B) by omega, toReal_B_add] at h
      have hmul : x * y ≤ (((ix.hi - B : Nat) : ℝ) / S) * (((iy.hi - B : Nat) : ℝ) / S) := by
        by_cases hy0 : 0 ≤ y
        · exact mul_le_mul hxh hyh hy0 (div_nonneg (Nat.cast_nonneg _) S_pos.le)
        · exact le_trans (by nlinarith) (mul_nonneg (div_nonneg (Nat.cast_nonneg _) S_pos.le) (div_nonneg (Nat.cast_nonneg _) S_pos.le))
      exact le_trans hmul (le_pMulHi _ _)
    · simp only [ble_of_not_le h2, Bool.false_eq_true, ↓reduceIte]
      have hle : pMulLo (ix.lo - B) (B - iy.hi) ≤ B :=
        le_trans (pMulLo_le_pMulHi _ _) (le_trans (pMulHi_mono (by omega) (by omega)) hP)
      rw [toReal_B_sub hle]
      have hyh : y ≤ -(((B - iy.hi : Nat) : ℝ) / S) := by
        have h := hy_in.2
        rwa [show iy.hi = B - (B - iy.hi) by omega, toReal_B_sub (by omega)] at h
      have hmul : (((ix.lo - B : Nat) : ℝ) / S) * (((B - iy.hi : Nat) : ℝ) / S) ≤ x * (-y) :=
        mul_le_mul hxl (by linarith) (div_nonneg (Nat.cast_nonneg _) S_pos.le) hx_nn
      have hpl := pMulLo_le (ix.lo - B) (B - iy.hi)
      linarith

lemma iPosPtMul_sound {x : ℝ} {ix : Iv} {s Mx Ms : Nat}
    (hx : InIvB x ix Mx) (hx0 : B ≤ ix.lo)
    (hs_lo : B - Ms ≤ s) (hs_hi : s ≤ B + Ms) (hMs : Ms ≤ B) (hP : pMulHi Mx Ms ≤ B) :
    InIvB (x * toReal s) (iPosPtMul ix s) (pMulHi Mx Ms) := by
  have hs_iv : InIvB (toReal s) ⟨s, s⟩ Ms := ⟨hs_lo, hs_hi, le_refl _, le_refl _⟩
  have h := iPosLMul_sound hx hs_iv hx0 hMs hP
  have heq : iPosPtMul ix s = iPosLMul ix ⟨s, s⟩ := by
    dsimp only [iPosPtMul, iPosLMul]
    by_cases h1 : B ≤ s
    · simp only [ble_of_le h1, ↓reduceIte]
    · simp only [ble_of_not_le h1, Bool.false_eq_true, ↓reduceIte]
  rwa [heq]

lemma iHalf_sound {x : ℝ} {ix : Iv} {Mx : Nat}
    (hx : InIvB x ix Mx) (hM : Mx ≤ B) :
    InIvB (x / 2) (iHalf ix) (Mx / 2 + 1) := by
  obtain ⟨hx_lo, hx_hi, hx_in⟩ := hx
  dsimp only [iHalf]
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h1 : B ≤ ix.lo
    · simp only [ble_of_le h1, ↓reduceIte]; omega
    · simp only [ble_of_not_le h1, Bool.false_eq_true, ↓reduceIte]; omega
  · by_cases h2 : B ≤ ix.hi
    · simp only [ble_of_le h2, ↓reduceIte]; omega
    · simp only [ble_of_not_le h2, Bool.false_eq_true, ↓reduceIte]; omega
  · by_cases h1 : B ≤ ix.lo
    · simp only [ble_of_le h1, ↓reduceIte]
      rw [toReal_B_add]
      have hx1 : ((ix.lo - B : Nat) : ℝ) / S ≤ x := by
        have h := hx_in.1; rwa [show ix.lo = B + (ix.lo - B) by omega, toReal_B_add] at h
      have hd : (((ix.lo - B) / 2 : Nat) : ℝ) ≤ ((ix.lo - B : Nat) : ℝ) / 2 :=
        nat_div_le_real (ix.lo - B) 2 (by decide)
      have hS := S_pos
      have : (((ix.lo - B) / 2 : Nat) : ℝ) / S ≤ (((ix.lo - B : Nat) : ℝ) / S) / 2 := by
        rw [div_le_iff₀ hS, div_right_comm, div_mul_cancel₀ _ hS.ne']
        exact hd
      linarith
    · simp only [ble_of_not_le h1, Bool.false_eq_true, ↓reduceIte]
      have hle : (B - ix.lo + 1) / 2 ≤ B := by omega
      rw [toReal_B_sub hle]
      have hx1 : -(((B - ix.lo : Nat) : ℝ) / S) ≤ x := by
        have h := hx_in.1; rwa [show ix.lo = B - (B - ix.lo) by omega, toReal_B_sub (by omega)] at h
      have hd : ((B - ix.lo : Nat) : ℝ) / 2 ≤ (((B - ix.lo + 1) / 2 : Nat) : ℝ) := by
        have h := real_div_le_ceil (B - ix.lo) 2 (by decide)
        rw [show B - ix.lo + 2 - 1 = B - ix.lo + 1 by omega] at h; exact h
      have hS := S_pos
      have : (((B - ix.lo : Nat) : ℝ) / S) / 2 ≤ (((B - ix.lo + 1) / 2 : Nat) : ℝ) / S := by
        rw [le_div_iff₀ hS, div_right_comm, div_mul_cancel₀ _ hS.ne']
        exact hd
      linarith
  · by_cases h2 : B ≤ ix.hi
    · simp only [ble_of_le h2, ↓reduceIte]
      rw [toReal_B_add]
      have hx2 : x ≤ ((ix.hi - B : Nat) : ℝ) / S := by
        have h := hx_in.2; rwa [show ix.hi = B + (ix.hi - B) by omega, toReal_B_add] at h
      have hd : ((ix.hi - B : Nat) : ℝ) / 2 ≤ (((ix.hi - B + 1) / 2 : Nat) : ℝ) := by
        have h := real_div_le_ceil (ix.hi - B) 2 (by decide)
        rw [show ix.hi - B + 2 - 1 = ix.hi - B + 1 by omega] at h; exact h
      have hS := S_pos
      have : (((ix.hi - B : Nat) : ℝ) / S) / 2 ≤ (((ix.hi - B + 1) / 2 : Nat) : ℝ) / S := by
        rw [le_div_iff₀ hS, div_right_comm, div_mul_cancel₀ _ hS.ne']
        exact hd
      linarith
    · simp only [ble_of_not_le h2, Bool.false_eq_true, ↓reduceIte]
      have hle : (B - ix.hi) / 2 ≤ B := by omega
      rw [toReal_B_sub hle]
      have hx2 : x ≤ -(((B - ix.hi : Nat) : ℝ) / S) := by
        have h := hx_in.2; rwa [show ix.hi = B - (B - ix.hi) by omega, toReal_B_sub (by omega)] at h
      have hd : (((B - ix.hi) / 2 : Nat) : ℝ) ≤ ((B - ix.hi : Nat) : ℝ) / 2 :=
        nat_div_le_real (B - ix.hi) 2 (by decide)
      have hS := S_pos
      have : (((B - ix.hi) / 2 : Nat) : ℝ) / S ≤ (((B - ix.hi : Nat) : ℝ) / S) / 2 := by
        rw [div_le_iff₀ hS, div_right_comm, div_mul_cancel₀ _ hS.ne']
        exact hd
      linarith

lemma iMul_sound {x y : ℝ} {ix iy : Iv} {Mx My : Nat}
    (hx : InIvB x ix Mx) (hy : InIvB y iy My) (hMx : Mx ≤ B) (hMy : My ≤ B)
    (hP : pMulHi Mx My ≤ B) :
    InIvB (x * y) (iMul ix iy) (pMulHi Mx My) := by
  dsimp only [iMul]
  by_cases h1 : B ≤ ix.lo
  · simp only [ble_of_le h1, ↓reduceIte]
    exact iPosLMul_sound hx hy h1 hMy hP
  · simp only [ble_of_not_le h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : ix.hi ≤ B
    · simp only [ble_of_le h2, ↓reduceIte]
      have hnx : InIvB (-x) ⟨2 * B - ix.hi, 2 * B - ix.lo⟩ Mx := iNeg_sound hx hMx
      have hprod := iPosLMul_sound hnx hy (by dsimp; omega) hMy hP
      simpa [neg_mul, neg_neg] using iNeg_sound hprod hP
    · simp only [ble_of_not_le h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : B ≤ iy.lo
      · simp only [ble_of_le h3, ↓reduceIte]
        have hcomm : pMulHi My Mx = pMulHi Mx My := by dsimp only [pMulHi]; rw [Nat.mul_comm]
        have hP' : pMulHi My Mx ≤ B := hcomm.symm ▸ hP
        have h := iPosLMul_sound hy hx h3 hMx hP'
        rw [hcomm, mul_comm] at h
        exact h
      · simp only [ble_of_not_le h3, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : iy.hi ≤ B
        · simp only [ble_of_le h4, ↓reduceIte]
          have hcomm : pMulHi My Mx = pMulHi Mx My := by dsimp only [pMulHi]; rw [Nat.mul_comm]
          have hP' : pMulHi My Mx ≤ B := hcomm.symm ▸ hP
          have hny : InIvB (-y) ⟨2 * B - iy.hi, 2 * B - iy.lo⟩ My := iNeg_sound hy hMy
          have hprod := iPosLMul_sound hny hx (by dsimp; omega) hMx hP'
          have hres := iNeg_sound hprod hP'
          rw [hcomm, neg_mul, neg_neg, mul_comm] at hres
          exact hres
        · simp only [ble_of_not_le h4, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hx_lo_b, hx_hi_b, hx_in⟩ := hx
          obtain ⟨hy_lo_b, hy_hi_b, hy_in⟩ := hy
          rw [oMax_eq_max, oMax_eq_max]
          have hxl_b : B - ix.lo ≤ Mx := by omega
          have hxh_b : ix.hi - B ≤ Mx := by omega
          have hyl_b : B - iy.lo ≤ My := by omega
          have hyh_b : iy.hi - B ≤ My := by omega
          have hm1 : pMulHi (B - ix.lo) (iy.hi - B) ≤ pMulHi Mx My := pMulHi_mono hxl_b hyh_b
          have hm2 : pMulHi (ix.hi - B) (B - iy.lo) ≤ pMulHi Mx My := pMulHi_mono hxh_b hyl_b
          have hm3 : pMulHi (B - ix.lo) (B - iy.lo) ≤ pMulHi Mx My := pMulHi_mono hxl_b hyl_b
          have hm4 : pMulHi (ix.hi - B) (iy.hi - B) ≤ pMulHi Mx My := pMulHi_mono hxh_b hyh_b
          have hmax_neg : max (pMulHi (B - ix.lo) (iy.hi - B)) (pMulHi (ix.hi - B) (B - iy.lo)) ≤ pMulHi Mx My :=
            max_le hm1 hm2
          have hmax_pos : max (pMulHi (B - ix.lo) (B - iy.lo)) (pMulHi (ix.hi - B) (iy.hi - B)) ≤ pMulHi Mx My :=
            max_le hm3 hm4
          have hx_lo : -(((B - ix.lo : Nat) : ℝ) / S) ≤ x := by
            have h := hx_in.1; rwa [show ix.lo = B - (B - ix.lo) by omega, toReal_B_sub (by omega)] at h
          have hx_hi : x ≤ ((ix.hi - B : Nat) : ℝ) / S := by
            have h := hx_in.2; rwa [show ix.hi = B + (ix.hi - B) by omega, toReal_B_add] at h
          have hy_lo : -(((B - iy.lo : Nat) : ℝ) / S) ≤ y := by
            have h := hy_in.1; rwa [show iy.lo = B - (B - iy.lo) by omega, toReal_B_sub (by omega)] at h
          have hy_hi : y ≤ ((iy.hi - B : Nat) : ℝ) / S := by
            have h := hy_in.2; rwa [show iy.hi = B + (iy.hi - B) by omega, toReal_B_add] at h
          refine ⟨Nat.sub_le_sub_left hmax_neg B, Nat.add_le_add_left hmax_pos B, ?_, ?_⟩
          · rw [toReal_B_sub (le_trans hmax_neg hP)]
            have h1 := le_pMulHi (B - ix.lo) (iy.hi - B)
            have h2 := le_pMulHi (ix.hi - B) (B - iy.lo)
            have hc1 : ((pMulHi (B - ix.lo) (iy.hi - B) : Nat) : ℝ) / S ≤
                ((max (pMulHi (B - ix.lo) (iy.hi - B)) (pMulHi (ix.hi - B) (B - iy.lo)) : Nat) : ℝ) / S :=
              (div_le_div_iff_of_pos_right S_pos).mpr (by exact_mod_cast le_max_left _ _)
            have hc2 : ((pMulHi (ix.hi - B) (B - iy.lo) : Nat) : ℝ) / S ≤
                ((max (pMulHi (B - ix.lo) (iy.hi - B)) (pMulHi (ix.hi - B) (B - iy.lo)) : Nat) : ℝ) / S :=
              (div_le_div_iff_of_pos_right S_pos).mpr (by exact_mod_cast le_max_right _ _)
            have hnn_max : 0 ≤ ((max (pMulHi (B - ix.lo) (iy.hi - B)) (pMulHi (ix.hi - B) (B - iy.lo)) : Nat) : ℝ) / S :=
              div_nonneg (Nat.cast_nonneg _) S_pos.le
            by_cases hx0 : 0 ≤ x <;> by_cases hy0 : 0 ≤ y
            · have : 0 ≤ x * y := mul_nonneg hx0 hy0; linarith
            · have : x * (-y) ≤ (((ix.hi - B : Nat) : ℝ) / S) * (((B - iy.lo : Nat) : ℝ) / S) :=
                mul_le_mul hx_hi (by linarith) (by linarith) (div_nonneg (Nat.cast_nonneg _) S_pos.le)
              linarith
            · have : (-x) * y ≤ (((B - ix.lo : Nat) : ℝ) / S) * (((iy.hi - B : Nat) : ℝ) / S) :=
                mul_le_mul (by linarith) hy_hi hy0 (div_nonneg (Nat.cast_nonneg _) S_pos.le)
              linarith
            · have : 0 ≤ x * y := mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hx0) (le_of_not_ge hy0)
              linarith
          · rw [toReal_B_add]
            have h3 := le_pMulHi (B - ix.lo) (B - iy.lo)
            have h4 := le_pMulHi (ix.hi - B) (iy.hi - B)
            have hc3 : ((pMulHi (B - ix.lo) (B - iy.lo) : Nat) : ℝ) / S ≤
                ((max (pMulHi (B - ix.lo) (B - iy.lo)) (pMulHi (ix.hi - B) (iy.hi - B)) : Nat) : ℝ) / S :=
              (div_le_div_iff_of_pos_right S_pos).mpr (by exact_mod_cast le_max_left _ _)
            have hc4 : ((pMulHi (ix.hi - B) (iy.hi - B) : Nat) : ℝ) / S ≤
                ((max (pMulHi (B - ix.lo) (B - iy.lo)) (pMulHi (ix.hi - B) (iy.hi - B)) : Nat) : ℝ) / S :=
              (div_le_div_iff_of_pos_right S_pos).mpr (by exact_mod_cast le_max_right _ _)
            have hnn_max : 0 ≤ ((max (pMulHi (B - ix.lo) (B - iy.lo)) (pMulHi (ix.hi - B) (iy.hi - B)) : Nat) : ℝ) / S :=
              div_nonneg (Nat.cast_nonneg _) S_pos.le
            by_cases hx0 : 0 ≤ x <;> by_cases hy0 : 0 ≤ y
            · have : x * y ≤ (((ix.hi - B : Nat) : ℝ) / S) * (((iy.hi - B : Nat) : ℝ) / S) :=
                mul_le_mul hx_hi hy_hi hy0 (div_nonneg (Nat.cast_nonneg _) S_pos.le)
              linarith
            · have : x * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx0 (le_of_not_ge hy0); linarith
            · have : x * y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hx0) hy0; linarith
            · have : (-x) * (-y) ≤ (((B - ix.lo : Nat) : ℝ) / S) * (((B - iy.lo : Nat) : ℝ) / S) :=
                mul_le_mul (by linarith) (by linarith) (by linarith) (div_nonneg (Nat.cast_nonneg _) S_pos.le)
              linarith

/-! #### Exponential Enclosure `expSmall`, `expPtLo`, `expPtHi`, `iExp` -/

def expSmall (r : Nat) : Nat :=
  let t := S + r / 9
  let t := S + (r * t) / (8 * S)
  let t := S + (r * t) / (7 * S)
  let t := S + (r * t) / (6 * S)
  let t := S + (r * t) / (5 * S)
  let t := S + (r * t) / (4 * S)
  let t := S + (r * t) / (3 * S)
  let t := S + (r * t) / (2 * S)
  S + (r * t) / S

def expPtLo (x : Nat) : Nat :=
  if Nat.ble B x then
    let p := x - B; let k := p / LN2_HI; let r := p - k * LN2_HI
    B + expSmall r * (2 ^ k)
  else
    let n := B - x; let k := (n + LN2_LO - 1) / LN2_LO; let r := k * LN2_LO - n
    B + expSmall r / (2 ^ k)

def expPtHi (x : Nat) : Nat :=
  if Nat.ble B x then
    let p := x - B; let k := p / LN2_LO; let r := p - k * LN2_LO
    B + (expSmall r + 4) * (2 ^ k)
  else
    let n := B - x; let k := n / LN2_HI; let r := n - k * LN2_HI; let r2 := LN2_HI - r
    B + (expSmall r2 + 4 + 2 ^ (k + 1) - 1) / (2 ^ (k + 1))

def iExp (x : Iv) : Iv := ⟨expPtLo x.lo, expPtHi x.hi⟩

/-- Helper for one Horner step `t_k = S + (r * t_{k+1}) / (k * S)` vs `E_k = 1 + (x / k) * E_{k+1}`. -/
private lemma exp_horner_step {r t_next k : Nat} {E_next : ℝ} (hk : 0 < k)
    (hlo : (t_next : ℝ) / S ≤ E_next) (hhi : E_next - (t_next : ℝ) / S ≤ c / (S : ℝ)) :
    let x : ℝ := (r : ℝ) / S
    let t_cur := S + (r * t_next) / (k * S)
    let E_cur : ℝ := 1 + x * E_next / k
    (t_cur : ℝ) / S ≤ E_cur ∧ E_cur - (t_cur : ℝ) / S ≤ (1 + x / k * c) / (S : ℝ) := by
  intro x t_cur E_cur
  have hS := S_pos
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hd_le : (((r * t_next) / (k * S) : Nat) : ℝ) ≤ ((r * t_next : Nat) : ℝ) / ((k * S : Nat) : ℝ) :=
    nat_div_le_real (r * t_next) (k * S) (Nat.mul_pos hk (by decide))
  have hd_lt : ((r * t_next : Nat) : ℝ) / ((k * S : Nat) : ℝ) < (((r * t_next) / (k * S) : Nat) : ℝ) + 1 :=
    real_div_lt_nat_div_add_one (r * t_next) (k * S) (Nat.mul_pos hk (by decide))
  have hq : ((r * t_next : Nat) : ℝ) / ((k * S : Nat) : ℝ) / S = x * ((t_next : ℝ) / S) / k := by
    dsimp only [x]; push_cast; field_simp
  have htc : (t_cur : ℝ) / S = 1 + (((r * t_next) / (k * S) : Nat) : ℝ) / S := by
    dsimp only [t_cur]; push_cast; field_simp
  have h1 : (((r * t_next) / (k * S) : Nat) : ℝ) / S ≤ x * ((t_next : ℝ) / S) / k := by
    rw [← hq]; exact (div_le_div_iff_of_pos_right hS).mpr hd_le
  have h2 : x * ((t_next : ℝ) / S) / k - (((r * t_next) / (k * S) : Nat) : ℝ) / S ≤ 1 / (S : ℝ) := by
    rw [← hq]; have := (div_lt_div_iff_of_pos_right hS).mpr hd_lt
    have : (((r * t_next) / (k * S) : Nat) : ℝ) / S + 1 / S = ((((r * t_next) / (k * S) : Nat) : ℝ) + 1) / S := by ring
    linarith
  have hdiff : E_cur - (t_cur : ℝ) / S =
      (x / k) * (E_next - (t_next : ℝ) / S) + (x * ((t_next : ℝ) / S) / k - (((r * t_next) / (k * S) : Nat) : ℝ) / S) := by
    dsimp only [E_cur]; rw [htc]; ring
  have hxk_nn : 0 ≤ x / k := by dsimp only [x]; positivity
  constructor
  · have : (x / k) * (E_next - (t_next : ℝ) / S) ≥ 0 := mul_nonneg hxk_nn (by linarith)
    linarith
  · have hmul : (x / k) * (E_next - (t_next : ℝ) / S) ≤ (x / k) * (c / (S : ℝ)) :=
      mul_le_mul_of_nonneg_left hhi hxk_nn
    have : (x / k) * (c / (S : ℝ)) + 1 / (S : ℝ) = (1 + x / k * c) / (S : ℝ) := by ring
    linarith

lemma expSmall_sound {r : Nat} (hr : r ≤ LN2_HI) :
    (expSmall r : ℝ) / S ≤ Real.exp ((r : ℝ) / S) ∧
    Real.exp ((r : ℝ) / S) ≤ ((expSmall r : ℝ) + 4) / S := by
  set x : ℝ := (r : ℝ) / S
  have hx0 : 0 ≤ x := by dsimp only [x]; positivity
  have hx_le : x ≤ 7 / 10 := by
    dsimp only [x]
    have hrR : (r : ℝ) ≤ (LN2_HI : ℝ) := by exact_mod_cast hr
    have h1 : (LN2_HI : ℝ) / S ≤ 7 / 10 := by norm_num [LN2_HI, S]
    have h2 : (r : ℝ) / S ≤ (LN2_HI : ℝ) / S := (div_le_div_iff_of_pos_right S_pos).mpr hrR
    linarith
  -- Step 9
  let t9 := S + r / 9
  let E9 : ℝ := 1 + x / 9
  have h9 : (t9 : ℝ) / S ≤ E9 ∧ E9 - (t9 : ℝ) / S ≤ (1 : ℝ) / S := by
    have hd_le : ((r / 9 : Nat) : ℝ) ≤ (r : ℝ) / 9 := nat_div_le_real r 9 (by decide)
    have hd_lt : (r : ℝ) / 9 < ((r / 9 : Nat) : ℝ) + 1 := real_div_lt_nat_div_add_one r 9 (by decide)
    have hS := S_pos
    have htc : (t9 : ℝ) / S = 1 + ((r / 9 : Nat) : ℝ) / S := by dsimp only [t9]; push_cast; field_simp
    have hx9 : x / 9 = ((r : ℝ) / 9) / S := by dsimp only [x]; ring
    rw [htc]; dsimp only [E9]; rw [hx9]
    have h1 : ((r / 9 : Nat) : ℝ) / S ≤ ((r : ℝ) / 9) / S := (div_le_div_iff_of_pos_right hS).mpr hd_le
    have h2 : ((r : ℝ) / 9) / S < (((r / 9 : Nat) : ℝ) + 1) / S := (div_lt_div_iff_of_pos_right hS).mpr hd_lt
    have h3 : (((r / 9 : Nat) : ℝ) + 1) / S = ((r / 9 : Nat) : ℝ) / S + 1 / S := by ring
    constructor <;> linarith
  -- Propagate through k = 8..1 with uniform constant c = 3 (since 1 + (0.7 / k) * 3 ≤ 3 for k ≥ 2, and 1 + 0.7 * 1.6 < 2.2)
  have hstep8 := exp_horner_step (r := r) (t_next := t9) (k := 8) (E_next := E9) (c := 1) (by decide) h9.1 h9.2
  have h8 : _ ∧ _ ≤ (2 : ℝ) / S := ⟨hstep8.1, le_trans hstep8.2 ((div_le_div_iff_of_pos_right S_pos).mpr (by linarith))⟩
  have hstep7 := exp_horner_step (r := r) (k := 7) (c := 2) (by decide) h8.1 h8.2
  have h7 : _ ∧ _ ≤ (2 : ℝ) / S := ⟨hstep7.1, le_trans hstep7.2 ((div_le_div_iff_of_pos_right S_pos).mpr (by linarith))⟩
  have hstep6 := exp_horner_step (r := r) (k := 6) (c := 2) (by decide) h7.1 h7.2
  have h6 : _ ∧ _ ≤ (2 : ℝ) / S := ⟨hstep6.1, le_trans hstep6.2 ((div_le_div_iff_of_pos_right S_pos).mpr (by linarith))⟩
  have hstep5 := exp_horner_step (r := r) (k := 5) (c := 2) (by decide) h6.1 h6.2
  have h5 : _ ∧ _ ≤ (2 : ℝ) / S := ⟨hstep5.1, le_trans hstep5.2 ((div_le_div_iff_of_pos_right S_pos).mpr (by linarith))⟩
  have hstep4 := exp_horner_step (r := r) (k := 4) (c := 2) (by decide) h5.1 h5.2
  have h4 : _ ∧ _ ≤ (2 : ℝ) / S := ⟨hstep4.1, le_trans hstep4.2 ((div_le_div_iff_of_pos_right S_pos).mpr (by linarith))⟩
  have hstep3 := exp_horner_step (r := r) (k := 3) (c := 2) (by decide) h4.1 h4.2
  have h3 : _ ∧ _ ≤ (2 : ℝ) / S := ⟨hstep3.1, le_trans hstep3.2 ((div_le_div_iff_of_pos_right S_pos).mpr (by linarith))⟩
  have hstep2 := exp_horner_step (r := r) (k := 2) (c := 2) (by decide) h3.1 h3.2
  have h2 : _ ∧ _ ≤ (2 : ℝ) / S := ⟨hstep2.1, le_trans hstep2.2 ((div_le_div_iff_of_pos_right S_pos).mpr (by linarith))⟩
  have hstep1 := exp_horner_step (r := r) (k := 1) (c := 2) (by decide) h2.1 h2.2
  set E1 : ℝ := 1 + x * (1 + x * (1 + x * (1 + x * (1 + x * (1 + x * (1 + x * (1 + x * (1 + x / 9) / 8) / 7) / 6) / 5) / 4) / 3) / 2) / 1
  have h1_lo : (expSmall r : ℝ) / S ≤ E1 := by
    have := hstep1.1; push_cast at this; simpa [expSmall, t9, E1, E9, x, one_mul, div_one] using this
  have h1_hi : E1 - (expSmall r : ℝ) / S ≤ (3 : ℝ) / S := by
    have hle3 : (1 + x / (1 : Nat) * 2) / (S : ℝ) ≤ (3 : ℝ) / S :=
      (div_le_div_iff_of_pos_right S_pos).mpr (by push_cast; linarith)
    have hb := le_trans hstep1.2 hle3
    push_cast at hb; simpa [expSmall, t9, E1, E9, x, one_mul, div_one] using hb
  -- Identify Horner polynomial with ∑ j ∈ range 10, x^j / j!
  have hpoly : E1 = ∑ j ∈ Finset.range 10, x ^ j / (j.factorial : ℝ) := by
    dsimp only [E1]; simp [Finset.sum_range_succ, Nat.factorial]; ring
  rw [hpoly] at h1_lo h1_hi
  have hsum_le : ∑ j ∈ Finset.range 10, x ^ j / (j.factorial : ℝ) ≤ Real.exp x :=
    Real.sum_le_exp_of_nonneg hx0 10
  have hrem : Real.exp x - ∑ j ∈ Finset.range 10, x ^ j / (j.factorial : ℝ) ≤ 1 / (S : ℝ) := by
    have hb := Real.exp_bound (x := x) (n := 10) (by rw [abs_of_nonneg hx0]; linarith) (by decide)
    have hle1 : Real.exp x - ∑ j ∈ Finset.range 10, x ^ j / (j.factorial : ℝ) ≤
        |x| ^ 10 * ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * 10)) := (abs_le.mp hb).2
    rw [abs_of_nonneg hx0] at hle1
    have hx10 : x ^ 10 ≤ (7 / 10 : ℝ) ^ 10 := pow_le_pow_left₀ hx0 hx_le 10
    have hnum : (7 / 10 : ℝ) ^ 10 * ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * 10)) ≤ 1 / (S : ℝ) := by
      norm_num [Nat.factorial, S]
    have hpos : (0 : ℝ) ≤ (Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * 10) := by positivity
    nlinarith
  have hadd4 : ((expSmall r : ℝ) + 4) / S = (expSmall r : ℝ) / S + 4 / (S : ℝ) := by ring
  have h31 : (3 : ℝ) / S + 1 / (S : ℝ) = 4 / (S : ℝ) := by ring
  constructor
  · exact le_trans h1_lo hsum_le
  · rw [hadd4]; linarith

lemma expSmall_le_three_S {r : Nat} (hr : r ≤ LN2_HI) : expSmall r + 4 ≤ 3 * S := by
  have h1 := (expSmall_sound hr).1
  have hexp : Real.exp ((r : ℝ) / S) ≤ 28 / 10 := by
    have hle1 : (r : ℝ) / S ≤ 1 := by
      have hrR : (r : ℝ) ≤ (LN2_HI : ℝ) := by exact_mod_cast hr
      have : (LN2_HI : ℝ) / S ≤ 1 := by norm_num [LN2_HI, S]
      have : (r : ℝ) / S ≤ (LN2_HI : ℝ) / S := (div_le_div_iff_of_pos_right S_pos).mpr hrR
      linarith
    exact le_trans (Real.exp_le_exp.mpr hle1) (by linarith [Real.exp_one_lt_d9])
  have hreal : (expSmall r : ℝ) / S ≤ 28 / 10 := le_trans h1 hexp
  have hnat : (expSmall r : ℝ) + 4 ≤ (3 * S : Nat) := by
    have hS := S_pos
    rw [div_le_iff₀ hS] at hreal
    push_cast; norm_num [S] at hreal ⊢; linarith
  exact_mod_cast hnat

lemma expPtLo_ge_B (x : Nat) : B ≤ expPtLo x := by
  dsimp only [expPtLo]; split <;> exact Nat.le_add_right B _

lemma expPtHi_ge_B (x : Nat) : B ≤ expPtHi x := by
  dsimp only [expPtHi]; split <;> exact Nat.le_add_right B _

lemma expPtLo_sound (x : Nat) : toReal (expPtLo x) ≤ Real.exp (toReal x) := by
  dsimp only [expPtLo]
  by_cases h : B ≤ x
  · simp only [ble_of_le h, ↓reduceIte]
    rw [toReal_B_add]
    set p := x - B; set k := p / LN2_HI; set r := p - k * LN2_HI
    have hdm : k * LN2_HI + p % LN2_HI = p := by
      have := Nat.div_add_mod p LN2_HI; rw [mul_comm] at this; exact this
    have hlt := Nat.mod_lt p (by decide : 0 < LN2_HI)
    have hr : r ≤ LN2_HI := by dsimp only [r]; omega
    have hp : p = k * LN2_HI + r := by dsimp only [r]; omega
    have hrx : (k : ℝ) * Real.log 2 + (r : ℝ) / S ≤ toReal x := by
      rw [show x = B + p by omega, toReal_B_add, hp]; push_cast
      have hln := ln2_bounds.2
      have h1 : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * ((LN2_HI : ℝ) / S) :=
        mul_le_mul_of_nonneg_left hln (Nat.cast_nonneg k)
      have h2 : ((k : ℝ) * (LN2_HI : ℝ) + (r : ℝ)) / S = (k : ℝ) * ((LN2_HI : ℝ) / S) + (r : ℝ) / S := by ring
      linarith
    have heq : Real.exp ((k : ℝ) * Real.log 2 + (r : ℝ) / S) = Real.exp ((r : ℝ) / S) * ((2 : ℝ) ^ k) := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num), mul_comm]
    calc (((expSmall r * 2 ^ k : Nat) : ℝ)) / S
        = ((expSmall r : ℝ) / S) * ((2 : ℝ) ^ k) := by push_cast; ring
      _ ≤ Real.exp ((r : ℝ) / S) * ((2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_right (expSmall_sound hr).1 (by positivity)
      _ = Real.exp ((k : ℝ) * Real.log 2 + (r : ℝ) / S) := heq.symm
      _ ≤ Real.exp (toReal x) := Real.exp_le_exp.mpr hrx
  · simp only [ble_of_not_le h, Bool.false_eq_true, ↓reduceIte]
    rw [toReal_B_add]
    set n := B - x; set k := (n + LN2_LO - 1) / LN2_LO; set r := k * LN2_LO - n
    have hdm : k * LN2_LO + (n + LN2_LO - 1) % LN2_LO = n + LN2_LO - 1 := by
      have := Nat.div_add_mod (n + LN2_LO - 1) LN2_LO; rw [mul_comm] at this; exact this
    have hlt := Nat.mod_lt (n + LN2_LO - 1) (by decide : 0 < LN2_LO)
    have hnk : n ≤ k * LN2_LO := by dsimp only [LN2_LO] at *; omega
    have hr : r ≤ LN2_HI := by dsimp only [r, LN2_LO, LN2_HI] at *; omega
    have hrx : (r : ℝ) / S - (k : ℝ) * Real.log 2 ≤ toReal x := by
      rw [show x = B - n by omega, toReal_B_sub (by omega)]
      have hln := ln2_bounds.1
      have h1 : (k : ℝ) * ((LN2_LO : ℝ) / S) ≤ (k : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hln (Nat.cast_nonneg k)
      have hrn : (r : ℝ) = (k : ℝ) * (LN2_LO : ℝ) - (n : ℝ) := by
        dsimp only [r]; rw [Nat.cast_sub hnk]; push_cast; ring
      have h2 : (r : ℝ) / S - (k : ℝ) * ((LN2_LO : ℝ) / S) = -((n : ℝ) / S) := by rw [hrn]; ring
      linarith
    have heq : Real.exp ((r : ℝ) / S - (k : ℝ) * Real.log 2) = Real.exp ((r : ℝ) / S) / ((2 : ℝ) ^ k) := by
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have hd : ((expSmall r / 2 ^ k : Nat) : ℝ) ≤ (expSmall r : ℝ) / ((2 : ℝ) ^ k) := by
      have := nat_div_le_real (expSmall r) (2 ^ k) (by positivity)
      simpa using this
    calc (((expSmall r / 2 ^ k : Nat) : ℝ)) / S
        ≤ ((expSmall r : ℝ) / ((2 : ℝ) ^ k)) / S := (div_le_div_iff_of_pos_right S_pos).mpr hd
      _ = ((expSmall r : ℝ) / S) / ((2 : ℝ) ^ k) := by ring
      _ ≤ Real.exp ((r : ℝ) / S) / ((2 : ℝ) ^ k) :=
          div_le_div_of_nonneg_right (expSmall_sound hr).1 (by positivity)
      _ = Real.exp ((r : ℝ) / S - (k : ℝ) * Real.log 2) := heq.symm
      _ ≤ Real.exp (toReal x) := Real.exp_le_exp.mpr hrx

lemma expPtHi_sound (x : Nat) : Real.exp (toReal x) ≤ toReal (expPtHi x) := by
  dsimp only [expPtHi]
  by_cases h : B ≤ x
  · simp only [ble_of_le h, ↓reduceIte]
    rw [toReal_B_add]
    set p := x - B; set k := p / LN2_LO; set r := p - k * LN2_LO
    have hdm : k * LN2_LO + p % LN2_LO = p := by
      have := Nat.div_add_mod p LN2_LO; rw [mul_comm] at this; exact this
    have hlt := Nat.mod_lt p (by decide : 0 < LN2_LO)
    have hr : r ≤ LN2_HI := by dsimp only [r, LN2_LO, LN2_HI] at *; omega
    have hp : p = k * LN2_LO + r := by dsimp only [r]; omega
    have hrx : toReal x ≤ (k : ℝ) * Real.log 2 + (r : ℝ) / S := by
      rw [show x = B + p by omega, toReal_B_add, hp]; push_cast
      have hln := ln2_bounds.1
      have h1 : (k : ℝ) * ((LN2_LO : ℝ) / S) ≤ (k : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hln (Nat.cast_nonneg k)
      have h2 : ((k : ℝ) * (LN2_LO : ℝ) + (r : ℝ)) / S = (k : ℝ) * ((LN2_LO : ℝ) / S) + (r : ℝ) / S := by ring
      linarith
    have heq : Real.exp ((k : ℝ) * Real.log 2 + (r : ℝ) / S) = Real.exp ((r : ℝ) / S) * ((2 : ℝ) ^ k) := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num), mul_comm]
    calc Real.exp (toReal x)
        ≤ Real.exp ((k : ℝ) * Real.log 2 + (r : ℝ) / S) := Real.exp_le_exp.mpr hrx
      _ = Real.exp ((r : ℝ) / S) * ((2 : ℝ) ^ k) := heq
      _ ≤ (((expSmall r : ℝ) + 4) / S) * ((2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_right (expSmall_sound hr).2 (by positivity)
      _ = ((((expSmall r + 4) * 2 ^ k : Nat) : ℝ)) / S := by push_cast; ring
  · simp only [ble_of_not_le h, Bool.false_eq_true, ↓reduceIte]
    rw [toReal_B_add]
    set n := B - x; set k := n / LN2_HI; set r := n - k * LN2_HI; set r2 := LN2_HI - r
    have hdm : k * LN2_HI + n % LN2_HI = n := by
      have := Nat.div_add_mod n LN2_HI; rw [mul_comm] at this; exact this
    have hlt := Nat.mod_lt n (by decide : 0 < LN2_HI)
    have hr_le : r ≤ LN2_HI := by dsimp only [r]; omega
    have hr2 : r2 ≤ LN2_HI := by dsimp only [r2]; omega
    have hn : n = k * LN2_HI + r := by dsimp only [r]; omega
    have hrx : toReal x ≤ (r2 : ℝ) / S - ((k + 1 : Nat) : ℝ) * Real.log 2 := by
      rw [show x = B - n by omega, toReal_B_sub (by omega)]
      have hln := ln2_bounds.2
      have h1 : ((k + 1 : Nat) : ℝ) * Real.log 2 ≤ ((k + 1 : Nat) : ℝ) * ((LN2_HI : ℝ) / S) :=
        mul_le_mul_of_nonneg_left hln (Nat.cast_nonneg _)
      have hr2_eq : (r2 : ℝ) = (LN2_HI : ℝ) - (r : ℝ) := by dsimp only [r2]; rw [Nat.cast_sub hr_le]
      have h2 : (r2 : ℝ) / S - ((k + 1 : Nat) : ℝ) * ((LN2_HI : ℝ) / S) = -((n : ℝ) / S) := by
        rw [hr2_eq, hn]; push_cast; ring
      linarith
    have heq : Real.exp ((r2 : ℝ) / S - ((k + 1 : Nat) : ℝ) * Real.log 2) =
        Real.exp ((r2 : ℝ) / S) / ((2 : ℝ) ^ (k + 1)) := by
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have hc : ((expSmall r2 + 4 : Nat) : ℝ) / ((2 : ℝ) ^ (k + 1)) ≤
        (((expSmall r2 + 4 + 2 ^ (k + 1) - 1) / 2 ^ (k + 1) : Nat) : ℝ) := by
      have := real_div_le_ceil (expSmall r2 + 4) (2 ^ (k + 1)) (by positivity)
      simpa using this
    calc Real.exp (toReal x)
        ≤ Real.exp ((r2 : ℝ) / S - ((k + 1 : Nat) : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hrx
      _ = Real.exp ((r2 : ℝ) / S) / ((2 : ℝ) ^ (k + 1)) := heq
      _ ≤ ((((expSmall r2 : ℝ) + 4) / S)) / ((2 : ℝ) ^ (k + 1)) :=
          div_le_div_of_nonneg_right (expSmall_sound hr2).2 (by positivity)
      _ = (((expSmall r2 + 4 : Nat) : ℝ) / ((2 : ℝ) ^ (k + 1))) / S := by push_cast; ring
      _ ≤ ((((expSmall r2 + 4 + 2 ^ (k + 1) - 1) / 2 ^ (k + 1) : Nat) : ℝ)) / S :=
          (div_le_div_iff_of_pos_right S_pos).mpr hc

lemma expPtHi_le_of_le_B {x : Nat} (hx : x ≤ B) : expPtHi x ≤ B + 2 * S := by
  dsimp only [expPtHi]
  by_cases h : B ≤ x
  · have hEq : x = B := le_antisymm hx h
    subst hEq
    simp only [ble_of_le (le_refl B), ↓reduceIte, Nat.sub_self, Nat.zero_div,
      Nat.zero_mul, pow_zero, mul_one]
    have : expSmall 0 + 4 ≤ 2 * S := by decide
    omega
  · simp only [ble_of_not_le h, Bool.false_eq_true, ↓reduceIte]
    set n := B - x; set k := n / LN2_HI; set r := n - k * LN2_HI; set r2 := LN2_HI - r
    have hr2 : r2 ≤ LN2_HI := by dsimp only [r2]; omega
    have h3 := expSmall_le_three_S hr2
    have h2k : 2 ≤ 2 ^ (k + 1) := by
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      rw [pow_succ]; omega
    have hdiv : (expSmall r2 + 4 + 2 ^ (k + 1) - 1) / 2 ^ (k + 1) ≤ 2 * S := by
      apply Nat.div_le_of_le_mul
      have hS1 : 1 ≤ S := by decide
      have h1 : 3 * S + 2 ^ (k + 1) ≤ 2 ^ (k + 1) * (2 * S) := by nlinarith
      omega
    omega

lemma expPtHi_le_of_le_add {x K : Nat} (hx : x ≤ B + K) :
    expPtHi x ≤ B + 3 * S * 2 ^ (K / LN2_LO) := by
  by_cases h : B ≤ x
  · dsimp only [expPtHi]
    simp only [ble_of_le h, ↓reduceIte]
    set p := x - B; set k := p / LN2_LO; set r := p - k * LN2_LO
    have hdm : k * LN2_LO + p % LN2_LO = p := by
      have := Nat.div_add_mod p LN2_LO; rw [mul_comm] at this; exact this
    have hlt := Nat.mod_lt p (by decide : 0 < LN2_LO)
    have hr : r ≤ LN2_HI := by dsimp only [r, LN2_LO, LN2_HI] at *; omega
    have hk : k ≤ K / LN2_LO := Nat.div_le_div_right (by omega)
    have h3 := expSmall_le_three_S hr
    have hp : 2 ^ k ≤ 2 ^ (K / LN2_LO) := Nat.pow_le_pow_right (by decide) hk
    exact Nat.add_le_add_left (Nat.mul_le_mul h3 hp) B
  · have hle := expPtHi_le_of_le_B (le_of_not_ge h)
    have h1 : 1 ≤ 2 ^ (K / LN2_LO) := Nat.one_le_pow _ 2 (by decide)
    nlinarith

lemma iExp_sound {x : ℝ} {ix : Iv} {K : Nat}
    (hx : InIv x ix) (hhi : ix.hi ≤ B + K) :
    InIvB (Real.exp x) (iExp ix) (3 * S * 2 ^ (K / LN2_LO)) := by
  refine ⟨by dsimp [iExp]; have := expPtLo_ge_B ix.lo; omega,
    expPtHi_le_of_le_add hhi,
    le_trans (expPtLo_sound ix.lo) (Real.exp_le_exp.mpr hx.1),
    le_trans (Real.exp_le_exp.mpr hx.2) (expPtHi_sound ix.hi)⟩

lemma iExp_sound_nonpos {x : ℝ} {ix : Iv}
    (hx : InIv x ix) (hhi : ix.hi ≤ B) :
    InIvB (Real.exp x) (iExp ix) (2 * S) := by
  refine ⟨by dsimp [iExp]; have := expPtLo_ge_B ix.lo; omega,
    expPtHi_le_of_le_B hhi,
    le_trans (expPtLo_sound ix.lo) (Real.exp_le_exp.mpr hx.1),
    le_trans (Real.exp_le_exp.mpr hx.2) (expPtHi_sound ix.hi)⟩

lemma ln10_lo_le : (LN10_LO : ℝ) / S ≤ Real.log 10 := by
  have h : expPtHi (B + LN10_LO) ≤ B + 10 * S := by decide +kernel
  have h1 : Real.exp ((LN10_LO : ℝ) / S) ≤ 10 := by
    calc Real.exp ((LN10_LO : ℝ) / S) = Real.exp (toReal (B + LN10_LO)) := by rw [toReal_B_add]
      _ ≤ toReal (expPtHi (B + LN10_LO)) := expPtHi_sound _
      _ ≤ toReal (B + 10 * S) := toReal_mono h
      _ = 10 := by rw [toReal_B_add]; push_cast; field_simp [S_pos.ne']
  have h2 := Real.log_le_log (Real.exp_pos _) h1
  rwa [Real.log_exp] at h2

lemma exp_one_ge_E_LO : ((expPtLo (B + S) - B : Nat) : ℝ) / S ≤ Real.exp 1 := by
  have h := expPtLo_sound (B + S)
  rw [show toReal (B + S) = 1 by rw [toReal_B_add, div_self S_pos.ne']] at h
  have hge := expPtLo_ge_B (B + S)
  rwa [show expPtLo (B + S) = B + (expPtLo (B + S) - B) by omega, toReal_B_add] at h

/-! #### Trigonometric Enclosure `scSmall`, `scPosPt`, `iSinCosPos` -/

def scSmall (r : Nat) : Nat × Nat :=
  let r2 := (r * r) / S
  let s1 := S - (r2 * S) / (72 * S)
  let s2 := S - (r2 * s1) / (42 * S)
  let s3 := S - (r2 * s2) / (20 * S)
  let s4 := S - (r2 * s3) / (6 * S)
  let sv := (r * s4) / S
  let c1 := S - (r2 * S) / (56 * S)
  let c2 := S - (r2 * c1) / (30 * S)
  let c3 := S - (r2 * c2) / (12 * S)
  let cv := S - (r2 * c3) / (2 * S)
  (sv, cv)

def scQuad (q4 sv cv : Nat) : Nat × Nat :=
  match q4 with
  | 0 => (B + sv, B + cv) | 1 => (B + cv, B - sv)
  | 2 => (B - sv, B - cv) | _ => (B - cv, B + sv)

def scPosPt (x : Nat) : Nat × Nat :=
  let q := x / PI2_MID; let r := x - q * PI2_MID
  let pair := if Nat.ble r PI4_MID then scSmall r
              else let p := scSmall (PI2_MID - r); (p.2, p.1)
  scQuad (q % 4) pair.1 pair.2

def iSinCosPos (x : Iv) : Iv × Iv :=
  let mid := (x.lo + x.hi) / 2
  let half := (x.hi - x.lo + 1) / 2
  let p := mid - B; let q := p / PI2_MID
  let rad := half + q * 17 + 16
  let sc := scPosPt p
  let sm := sc.1; let cm := sc.2
  (⟨oMax (B - S) (sm - rad), oMin (B + S) (sm + rad)⟩,
   ⟨oMax (B - S) (cm - rad), oMin (B + S) (cm + rad)⟩)

/-- Helper: if `f 0 = 0` and `f' ≥ 0` on `[0, 1]`, then `0 ≤ f x` on `[0, 1]`. -/
private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hf0 : f 0 = 0) (hd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hnn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f' x) :
    ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x := by
  have hmono : MonotoneOn f (Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hd x (interior_subset hx)).deriv]
        exact hnn x (interior_subset hx))
  intro x hx
  have := hmono ⟨le_refl 0, by norm_num⟩ hx hx.1
  linarith

private lemma sin_cos_taylor_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (let pSin := x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880
     let pCos := 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320
     pSin - x ^ 11 / 39916800 ≤ Real.sin x ∧ Real.sin x ≤ pSin ∧
     pCos - x ^ 10 / 3628800 ≤ Real.cos x ∧ Real.cos x ≤ pCos) := by
  -- 11 iterated steps from cos ≤ 1 on [0, 1]
  have h0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ 1 - Real.cos t := fun t _ => by linarith [Real.cos_le_one t]
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ t - Real.sin t :=
    nonneg_of_hasDerivAt_nonneg (by simp)
      (fun t _ => (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)) h0
  have h2 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ Real.cos t - (1 - t ^ 2 / 2) :=
    nonneg_of_hasDerivAt_nonneg (by simp)
      (fun t _ => by
        have hd := (Real.hasDerivAt_cos t).sub (((hasDerivAt_id t).pow 2).div_const 2 |>.const_sub 1)
        dsimp only [id_eq] at hd
        have hv : -Real.sin t - -((2 : ℕ) * t ^ (2 - 1) * 1 / 2) = t - Real.sin t := by norm_num; ring
        rwa [hv] at hd) h1
  have h3 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ Real.sin t - (t - t ^ 3 / 6) :=
    nonneg_of_hasDerivAt_nonneg (by simp)
      (fun t _ => by
        have hd := (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 3).div_const 6))
        dsimp only [id_eq] at hd
        have hv : Real.cos t - (1 - (3 : ℕ) * t ^ (3 - 1) * 1 / 6) = Real.cos t - (1 - t ^ 2 / 2) := by norm_num; ring
        rwa [hv] at hd) h2
  have h4 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t :=
    nonneg_of_hasDerivAt_nonneg (by simp)
      (fun t _ => by
        have hd := ((((hasDerivAt_id t).pow 2).div_const 2 |>.const_sub 1).add (((hasDerivAt_id t).pow 4).div_const 24)).sub (Real.hasDerivAt_cos t)
        dsimp only [id_eq] at hd
        have hv : -((2 : ℕ) * t ^ (2 - 1) * 1 / 2) + (4 : ℕ) * t ^ (4 - 1) * 1 / 24 - -Real.sin t =
            Real.sin t - (t - t ^ 3 / 6) := by norm_num; ring
        rwa [hv] at hd) h3
  have h5 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t :=
    nonneg_of_hasDerivAt_nonneg (by simp)
      (fun t _ => by
        have hd := (((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 3).div_const 6)).add (((hasDerivAt_id t).pow 5).div_const 120)).sub (Real.hasDerivAt_sin t)
        dsimp only [id_eq] at hd
        have hv : 1 - (3 : ℕ) * t ^ (3 - 1) * 1 / 6 + (5 : ℕ) * t ^ (5 - 1) * 1 / 120 - Real.cos t =
            (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t := by norm_num; ring
        rwa [hv] at hd) h4
  have h6 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) :=
    nonneg_of_hasDerivAt_nonneg (by simp)
      (fun t _ => by
        have hd := (Real.hasDerivAt_cos t).sub
          (((((hasDerivAt_id t).pow 2).div_const 2 |>.const_sub 1).add (((hasDerivAt_id t).pow 4).div_const 24)).sub (((hasDerivAt_id t).pow 6).div_const 720))
        dsimp only [id_eq] at hd
        have hv : -Real.sin t - (-((2 : ℕ) * t ^ (2 - 1) * 1 / 2) + (4 : ℕ) * t ^ (4 - 1) * 1 / 24 - (6 : ℕ) * t ^ (6 - 1) * 1 / 720) =
            (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t := by norm_num; ring
        rwa [hv] at hd) h5
  have h7 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040) :=
    nonneg_of_hasDerivAt_nonneg (by simp)
      (fun t _ => by
        have hd := (Real.hasDerivAt_sin t).sub
          ((((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 3).div_const 6)).add (((hasDerivAt_id t).pow 5).div_const 120)).sub (((hasDerivAt_id t).pow 7).div_const 5040))
        dsimp only [id_eq] at hd
        have hv : Real.cos t - (1 - (3 : ℕ) * t ^ (3 - 1) * 1 / 6 + (5 : ℕ) * t ^ (5 - 1) * 1 / 120 - (7 : ℕ) * t ^ (7 - 1) * 1 / 5040) =
            Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) := by norm_num; ring
        rwa [hv] at hd) h6
  have h8 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t :=
    nonneg_of_hasDerivAt_nonneg (by simp)
      (fun t _ => by
        have hd := ((((((hasDerivAt_id t).pow 2).div_const 2 |>.const_sub 1).add (((hasDerivAt_id t).pow 4).div_const 24)).sub (((hasDerivAt_id t).pow 6).div_const 720)).add (((hasDerivAt_id t).pow 8).div_const 40320)).sub (Real.hasDerivAt_cos t)
        dsimp only [id_eq] at hd
        have hv : -((2 : ℕ) * t ^ (2 - 1) * 1 / 2) + (4 : ℕ) * t ^ (4 - 1) * 1 / 24 - (6 : ℕ) * t ^ (6 - 1) * 1 / 720 + (8 : ℕ) * t ^ (8 - 1) * 1 / 40320 - -Real.sin t =
            Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040) := by norm_num; ring
        rwa [hv] at hd) h7
  have h9 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t :=
    nonneg_of_hasDerivAt_nonneg (by simp)
      (fun t _ => by
        have hd := (((((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 3).div_const 6)).add (((hasDerivAt_id t).pow 5).div_const 120)).sub (((hasDerivAt_id t).pow 7).div_const 5040)).add (((hasDerivAt_id t).pow 9).div_const 362880)).sub (Real.hasDerivAt_sin t)
        dsimp only [id_eq] at hd
        have hv : 1 - (3 : ℕ) * t ^ (3 - 1) * 1 / 6 + (5 : ℕ) * t ^ (5 - 1) * 1 / 120 - (7 : ℕ) * t ^ (7 - 1) * 1 / 5040 + (9 : ℕ) * t ^ (9 - 1) * 1 / 362880 - Real.cos t =
            (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t := by norm_num; ring
        rwa [hv] at hd) h8
  have h10 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800) :=
    nonneg_of_hasDerivAt_nonneg (by simp)
      (fun t _ => by
        have hd := (Real.hasDerivAt_cos t).sub
          (((((((hasDerivAt_id t).pow 2).div_const 2 |>.const_sub 1).add (((hasDerivAt_id t).pow 4).div_const 24)).sub (((hasDerivAt_id t).pow 6).div_const 720)).add (((hasDerivAt_id t).pow 8).div_const 40320)).sub (((hasDerivAt_id t).pow 10).div_const 3628800))
        dsimp only [id_eq] at hd
        have hv : -Real.sin t - (-((2 : ℕ) * t ^ (2 - 1) * 1 / 2) + (4 : ℕ) * t ^ (4 - 1) * 1 / 24 - (6 : ℕ) * t ^ (6 - 1) * 1 / 720 + (8 : ℕ) * t ^ (8 - 1) * 1 / 40320 - (10 : ℕ) * t ^ (10 - 1) * 1 / 3628800) =
            (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t := by norm_num; ring
        rwa [hv] at hd) h9
  have h11 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800) :=
    nonneg_of_hasDerivAt_nonneg (by simp)
      (fun t _ => by
        have hd := (Real.hasDerivAt_sin t).sub
          ((((((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 3).div_const 6)).add (((hasDerivAt_id t).pow 5).div_const 120)).sub (((hasDerivAt_id t).pow 7).div_const 5040)).add (((hasDerivAt_id t).pow 9).div_const 362880)).sub (((hasDerivAt_id t).pow 11).div_const 39916800))
        dsimp only [id_eq] at hd
        have hv : Real.cos t - (1 - (3 : ℕ) * t ^ (3 - 1) * 1 / 6 + (5 : ℕ) * t ^ (5 - 1) * 1 / 120 - (7 : ℕ) * t ^ (7 - 1) * 1 / 5040 + (9 : ℕ) * t ^ (9 - 1) * 1 / 362880 - (11 : ℕ) * t ^ (11 - 1) * 1 / 39916800) =
            Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800) := by norm_num; ring
        rwa [hv] at hd) h10
  exact ⟨by linarith [h11 x hx], by linarith [h9 x hx], by linarith [h10 x hx], by linarith [h8 x hx]⟩

/-- Helper for one alternating Horner step `t_cur = S - (r2 * t_next) / (d * S)` vs `E_cur = 1 - (x2 / d) * E_next`. -/
private lemma sc_horner_step {r2 t_next d : Nat} {x2 E_next c : ℝ}
    (hd : 2 ≤ d) (hr2 : r2 ≤ S) (htn : t_next ≤ S)
    (hx2_nn : 0 ≤ x2) (hx2_le : x2 ≤ 1)
    (hr2_err : |(r2 : ℝ) / S - x2| ≤ 1 / (S : ℝ))
    (hE_lo : 0 ≤ E_next) (hE_hi : E_next ≤ 1)
    (hprev : |(t_next : ℝ) / S - E_next| ≤ c / (S : ℝ)) :
    let t_cur := S - (r2 * t_next) / (d * S)
    let E_cur : ℝ := 1 - x2 * E_next / d
    t_cur ≤ S ∧ 0 ≤ E_cur ∧ E_cur ≤ 1 ∧
    |(t_cur : ℝ) / S - E_cur| ≤ (1 + (1 + c) / (d : ℝ)) / (S : ℝ) := by
  intro t_cur E_cur
  have hS := S_pos
  have hd_pos : 0 < d := by omega
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hq_le : (r2 * t_next) / (d * S) ≤ S := by
    apply Nat.div_le_of_le_mul
    have : r2 * t_next ≤ S * S := Nat.mul_le_mul hr2 htn
    nlinarith
  have hd1 : (((r2 * t_next) / (d * S) : Nat) : ℝ) ≤ ((r2 * t_next : Nat) : ℝ) / ((d * S : Nat) : ℝ) :=
    nat_div_le_real (r2 * t_next) (d * S) (Nat.mul_pos hd_pos (by decide))
  have hd2 : ((r2 * t_next : Nat) : ℝ) / ((d * S : Nat) : ℝ) < (((r2 * t_next) / (d * S) : Nat) : ℝ) + 1 :=
    real_div_lt_nat_div_add_one (r2 * t_next) (d * S) (Nat.mul_pos hd_pos (by decide))
  have hdiv_err : |(((r2 * t_next) / (d * S) : Nat) : ℝ) / S - ((r2 : ℝ) / S) * ((t_next : ℝ) / S) / d| ≤ 1 / (S : ℝ) := by
    have heq : ((r2 * t_next : Nat) : ℝ) / ((d * S : Nat) : ℝ) / S = ((r2 : ℝ) / S) * ((t_next : ℝ) / S) / d := by
      push_cast; field_simp
    rw [abs_le]
    have h1 := (div_le_div_iff_of_pos_right hS).mpr hd1
    have h2 := (div_lt_div_iff_of_pos_right hS).mpr hd2
    rw [heq] at h1 h2
    have : ((((r2 * t_next) / (d * S) : Nat) : ℝ) + 1) / S = (((r2 * t_next) / (d * S) : Nat) : ℝ) / S + 1 / S := by ring
    constructor <;> linarith
  have hprod_err : |((r2 : ℝ) / S) * ((t_next : ℝ) / S) - x2 * E_next| ≤ (1 + c) / (S : ℝ) := by
    have hsp : ((r2 : ℝ) / S) * ((t_next : ℝ) / S) - x2 * E_next =
        ((r2 : ℝ) / S) * ((t_next : ℝ) / S - E_next) + ((r2 : ℝ) / S - x2) * E_next := by ring
    rw [hsp]
    have hr2_le1 : |(r2 : ℝ) / S| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), div_le_one hS]; exact_mod_cast hr2
    have h1 : |((r2 : ℝ) / S) * ((t_next : ℝ) / S - E_next)| ≤ c / (S : ℝ) := by
      rw [abs_mul]
      calc |(r2 : ℝ) / S| * |(t_next : ℝ) / S - E_next| ≤ 1 * (c / (S : ℝ)) :=
            mul_le_mul hr2_le1 hprev (abs_nonneg _) (by norm_num)
        _ = c / (S : ℝ) := one_mul _
    have h2 : |((r2 : ℝ) / S - x2) * E_next| ≤ 1 / (S : ℝ) := by
      rw [abs_mul, abs_of_nonneg hE_lo]
      calc |(r2 : ℝ) / S - x2| * E_next ≤ (1 / (S : ℝ)) * 1 :=
            mul_le_mul hr2_err hE_hi hE_lo (by positivity)
        _ = 1 / (S : ℝ) := mul_one _
    calc |((r2 : ℝ) / S) * ((t_next : ℝ) / S - E_next) + ((r2 : ℝ) / S - x2) * E_next|
        ≤ |((r2 : ℝ) / S) * ((t_next : ℝ) / S - E_next)| + |((r2 : ℝ) / S - x2) * E_next| := abs_add_le _ _
      _ ≤ c / (S : ℝ) + 1 / (S : ℝ) := by linarith
      _ = (1 + c) / (S : ℝ) := by ring
  have hxe_nn : 0 ≤ x2 * E_next / d := div_nonneg (mul_nonneg hx2_nn hE_lo) (by linarith)
  have hxe_le : x2 * E_next / d ≤ 1 / 2 := by
    have hnum : x2 * E_next ≤ 1 := by
      calc x2 * E_next ≤ 1 * 1 := mul_le_mul hx2_le hE_hi hE_lo (by norm_num)
        _ = 1 := one_mul 1
    rw [div_le_iff₀ (by linarith)]; linarith
  refine ⟨Nat.sub_le _ _, by dsimp only [E_cur]; linarith, by dsimp only [E_cur]; linarith, ?_⟩
  have htc : (t_cur : ℝ) / S = 1 - (((r2 * t_next) / (d * S) : Nat) : ℝ) / S := by
    dsimp only [t_cur]; rw [Nat.cast_sub hq_le]; field_simp
  rw [htc]; dsimp only [E_cur]
  have hsp : (1 - (((r2 * t_next) / (d * S) : Nat) : ℝ) / S) - (1 - x2 * E_next / d) =
      -((((r2 * t_next) / (d * S) : Nat) : ℝ) / S - ((r2 : ℝ) / S) * ((t_next : ℝ) / S) / d) -
      (((r2 : ℝ) / S) * ((t_next : ℝ) / S) - x2 * E_next) / d := by ring
  rw [hsp]
  have hq2 : |(((r2 : ℝ) / S) * ((t_next : ℝ) / S) - x2 * E_next) / d| ≤ ((1 + c) / (d : ℝ)) / (S : ℝ) := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < d)]
    calc |((r2 : ℝ) / S) * ((t_next : ℝ) / S) - x2 * E_next| / d
        ≤ ((1 + c) / (S : ℝ)) / d := div_le_div_of_nonneg_right hprod_err (by linarith)
      _ = ((1 + c) / (d : ℝ)) / (S : ℝ) := by ring
  calc |-((((r2 * t_next) / (d * S) : Nat) : ℝ) / S - ((r2 : ℝ) / S) * ((t_next : ℝ) / S) / d) -
          (((r2 : ℝ) / S) * ((t_next : ℝ) / S) - x2 * E_next) / d|
      ≤ |-((((r2 * t_next) / (d * S) : Nat) : ℝ) / S - ((r2 : ℝ) / S) * ((t_next : ℝ) / S) / d)| +
        |(((r2 : ℝ) / S) * ((t_next : ℝ) / S) - x2 * E_next) / d| := abs_sub _ _
    _ = |(((r2 * t_next) / (d * S) : Nat) : ℝ) / S - ((r2 : ℝ) / S) * ((t_next : ℝ) / S) / d| +
        |(((r2 : ℝ) / S) * ((t_next : ℝ) / S) - x2 * E_next) / d| := by rw [abs_neg]
    _ ≤ 1 / (S : ℝ) + ((1 + c) / (d : ℝ)) / (S : ℝ) := by linarith
    _ = (1 + (1 + c) / (d : ℝ)) / (S : ℝ) := by ring

lemma scSmall_sound {r : Nat} (hr : r ≤ PI4_MID) :
    (scSmall r).1 ≤ S ∧ (scSmall r).2 ≤ S ∧
    |((scSmall r).1 : ℝ) / S - Real.sin ((r : ℝ) / S)| ≤ 8 / (S : ℝ) ∧
    |((scSmall r).2 : ℝ) / S - Real.cos ((r : ℝ) / S)| ≤ 8 / (S : ℝ) := by
  have hS := S_pos
  have hr_le_S : r ≤ S := le_trans hr (by decide : PI4_MID ≤ S)
  set x : ℝ := (r : ℝ) / S
  have hx0 : 0 ≤ x := by dsimp only [x]; positivity
  have hx8 : x ≤ 4 / 5 := by
    dsimp only [x]
    have hrR : (r : ℝ) ≤ (PI4_MID : ℝ) := by exact_mod_cast hr
    have h1 : (PI4_MID : ℝ) / S ≤ 4 / 5 := by norm_num [PI4_MID, S]
    have h2 : (r : ℝ) / S ≤ (PI4_MID : ℝ) / S := (div_le_div_iff_of_pos_right hS).mpr hrR
    linarith
  have hx1 : x ≤ 1 := by linarith
  have hx2_nn : 0 ≤ x ^ 2 := sq_nonneg x
  have hx2_le : x ^ 2 ≤ 1 := by nlinarith
  set r2 := (r * r) / S
  have hr2_le : r2 ≤ S := by
    dsimp only [r2]; apply Nat.div_le_of_le_mul; exact Nat.mul_le_mul hr_le_S hr_le_S
  have hr2_err : |(r2 : ℝ) / S - x ^ 2| ≤ 1 / (S : ℝ) := by
    have h1 := nat_div_le_real (r * r) S (by decide)
    have h2 := real_div_lt_nat_div_add_one (r * r) S (by decide)
    have heq : ((r * r : Nat) : ℝ) / S / S = x ^ 2 := by dsimp only [x]; push_cast; ring
    rw [abs_le]
    have h1' := (div_le_div_iff_of_pos_right hS).mpr h1
    have h2' := (div_lt_div_iff_of_pos_right hS).mpr h2
    rw [heq] at h1' h2'
    have : (((r2 : ℝ) + 1) / S) = (r2 : ℝ) / S + 1 / S := by ring
    constructor <;> linarith
  have hbase : |(S : ℝ) / S - (1 : ℝ)| ≤ (0 : ℝ) / S := by rw [div_self hS.ne', sub_self, abs_zero, zero_div]
  -- Sine Horner chain
  have hs1 := sc_horner_step (r2 := r2) (t_next := S) (d := 72) (x2 := x ^ 2) (E_next := 1) (c := 0)
    (by decide) hr2_le (le_refl S) hx2_nn hx2_le hr2_err (by norm_num) (le_refl 1) hbase
  have hs1_e : _ ≤ (2 : ℝ) / S := le_trans hs1.2.2.2 ((div_le_div_iff_of_pos_right hS).mpr (by norm_num))
  have hs2 := sc_horner_step (r2 := r2) (d := 42) (x2 := x ^ 2) (c := 2)
    (by decide) hr2_le hs1.1 hx2_nn hx2_le hr2_err hs1.2.1 hs1.2.2.1 hs1_e
  have hs2_e : _ ≤ (2 : ℝ) / S := le_trans hs2.2.2.2 ((div_le_div_iff_of_pos_right hS).mpr (by norm_num))
  have hs3 := sc_horner_step (r2 := r2) (d := 20) (x2 := x ^ 2) (c := 2)
    (by decide) hr2_le hs2.1 hx2_nn hx2_le hr2_err hs2.2.1 hs2.2.2.1 hs2_e
  have hs3_e : _ ≤ (2 : ℝ) / S := le_trans hs3.2.2.2 ((div_le_div_iff_of_pos_right hS).mpr (by norm_num))
  have hs4 := sc_horner_step (r2 := r2) (d := 6) (x2 := x ^ 2) (c := 2)
    (by decide) hr2_le hs3.1 hx2_nn hx2_le hr2_err hs3.2.1 hs3.2.2.1 hs3_e
  have hs4_e : _ ≤ (2 : ℝ) / S := le_trans hs4.2.2.2 ((div_le_div_iff_of_pos_right hS).mpr (by norm_num))
  -- Cosine Horner chain
  have hc1 := sc_horner_step (r2 := r2) (t_next := S) (d := 56) (x2 := x ^ 2) (E_next := 1) (c := 0)
    (by decide) hr2_le (le_refl S) hx2_nn hx2_le hr2_err (by norm_num) (le_refl 1) hbase
  have hc1_e : _ ≤ (2 : ℝ) / S := le_trans hc1.2.2.2 ((div_le_div_iff_of_pos_right hS).mpr (by norm_num))
  have hc2 := sc_horner_step (r2 := r2) (d := 30) (x2 := x ^ 2) (c := 2)
    (by decide) hr2_le hc1.1 hx2_nn hx2_le hr2_err hc1.2.1 hc1.2.2.1 hc1_e
  have hc2_e : _ ≤ (2 : ℝ) / S := le_trans hc2.2.2.2 ((div_le_div_iff_of_pos_right hS).mpr (by norm_num))
  have hc3 := sc_horner_step (r2 := r2) (d := 12) (x2 := x ^ 2) (c := 2)
    (by decide) hr2_le hc2.1 hx2_nn hx2_le hr2_err hc2.2.1 hc2.2.2.1 hc2_e
  have hc3_e : _ ≤ (2 : ℝ) / S := le_trans hc3.2.2.2 ((div_le_div_iff_of_pos_right hS).mpr (by norm_num))
  have hc4 := sc_horner_step (r2 := r2) (d := 2) (x2 := x ^ 2) (c := 2)
    (by decide) hr2_le hc3.1 hx2_nn hx2_le hr2_err hc3.2.1 hc3.2.2.1 hc3_e
  have hc4_e : _ ≤ (3 : ℝ) / S := le_trans hc4.2.2.2 ((div_le_div_iff_of_pos_right hS).mpr (by norm_num))
  -- Final sin step: sv = (r * s4) / S
  set s4 := S - (r2 * (S - (r2 * (S - (r2 * (S - (r2 * S) / (72 * S))) / (42 * S))) / (20 * S))) / (6 * S)
  set sv := (r * s4) / S
  set cv := S - (r2 * (S - (r2 * (S - (r2 * (S - (r2 * S) / (56 * S))) / (30 * S))) / (12 * S))) / (2 * S)
  have hsv_le : sv ≤ S := by
    dsimp only [sv]; apply Nat.div_le_of_le_mul; exact Nat.mul_le_mul hr_le_S hs4.1
  have hsv_div : |(sv : ℝ) / S - x * ((s4 : ℝ) / S)| ≤ 1 / (S : ℝ) := by
    have h1 := nat_div_le_real (r * s4) S (by decide)
    have h2 := real_div_lt_nat_div_add_one (r * s4) S (by decide)
    have heq : ((r * s4 : Nat) : ℝ) / S / S = x * ((s4 : ℝ) / S) := by dsimp only [x]; push_cast; ring
    rw [abs_le]
    have h1' := (div_le_div_iff_of_pos_right hS).mpr h1
    have h2' := (div_lt_div_iff_of_pos_right hS).mpr h2
    rw [heq] at h1' h2'
    have : ((sv : ℝ) + 1) / S = (sv : ℝ) / S + 1 / S := by ring
    constructor <;> linarith
  have hpSin : x * (1 - x ^ 2 * (1 - x ^ 2 * (1 - x ^ 2 * (1 - x ^ 2 * 1 / 72) / 42) / 20) / 6) =
      x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by ring
  have hpCos : 1 - x ^ 2 * (1 - x ^ 2 * (1 - x ^ 2 * (1 - x ^ 2 * 1 / 56) / 30) / 12) / 2 =
      1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by ring
  push_cast at hs4_e hc4_e
  have htay := sin_cos_taylor_Icc ⟨hx0, hx1⟩
  have hrem_sin : x ^ 11 / 39916800 ≤ 1 / (S : ℝ) := by
    have hp : x ^ 11 ≤ (4 / 5 : ℝ) ^ 11 := pow_le_pow_left₀ hx0 hx8 11
    have hnum : (4 / 5 : ℝ) ^ 11 / 39916800 ≤ 1 / (S : ℝ) := by norm_num [S]
    linarith
  have hrem_cos : x ^ 10 / 3628800 ≤ 3 / (S : ℝ) := by
    have hp : x ^ 10 ≤ (4 / 5 : ℝ) ^ 10 := pow_le_pow_left₀ hx0 hx8 10
    have hnum : (4 / 5 : ℝ) ^ 10 / 3628800 ≤ 3 / (S : ℝ) := by norm_num [S]
    linarith
  refine ⟨hsv_le, hc4.1, ?_, ?_⟩
  · change |(sv : ℝ) / S - Real.sin x| ≤ 8 / (S : ℝ)
    set ps := x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880
    have hmul : |x * ((s4 : ℝ) / S) - ps| ≤ 2 / (S : ℝ) := by
      rw [← hpSin, ← mul_sub, abs_mul, abs_of_nonneg hx0]
      calc x * |(s4 : ℝ) / S - _| ≤ 1 * (2 / (S : ℝ)) := mul_le_mul hx1 hs4_e (abs_nonneg _) (by norm_num)
        _ = 2 / (S : ℝ) := one_mul _
    have hsin_err : |ps - Real.sin x| ≤ 1 / (S : ℝ) := by
      rw [abs_le]; constructor <;> linarith [htay.1, htay.2.1]
    have h1 := abs_add_le ((sv : ℝ) / S - x * ((s4 : ℝ) / S)) (x * ((s4 : ℝ) / S) - ps)
    rw [show ((sv : ℝ) / S - x * ((s4 : ℝ) / S)) + (x * ((s4 : ℝ) / S) - ps) = (sv : ℝ) / S - ps by ring] at h1
    have h2 := abs_add_le ((sv : ℝ) / S - ps) (ps - Real.sin x)
    rw [show ((sv : ℝ) / S - ps) + (ps - Real.sin x) = (sv : ℝ) / S - Real.sin x by ring] at h2
    have h8 : 1 / (S : ℝ) + 2 / (S : ℝ) + 1 / (S : ℝ) ≤ 8 / (S : ℝ) := by
      rw [show 1 / (S : ℝ) + 2 / (S : ℝ) + 1 / (S : ℝ) = 4 / (S : ℝ) by ring]
      exact (div_le_div_iff_of_pos_right hS).mpr (by norm_num)
    linarith
  · change |(cv : ℝ) / S - Real.cos x| ≤ 8 / (S : ℝ)
    set pc := 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320
    have hcv_err : |(cv : ℝ) / S - pc| ≤ 3 / (S : ℝ) := by rwa [hpCos] at hc4_e
    have hcos_err : |pc - Real.cos x| ≤ 3 / (S : ℝ) := by
      rw [abs_le]; constructor <;> linarith [htay.2.2.1, htay.2.2.2]
    have h1 := abs_add_le ((cv : ℝ) / S - pc) (pc - Real.cos x)
    rw [show ((cv : ℝ) / S - pc) + (pc - Real.cos x) = (cv : ℝ) / S - Real.cos x by ring] at h1
    have h8 : 3 / (S : ℝ) + 3 / (S : ℝ) ≤ 8 / (S : ℝ) := by
      rw [show 3 / (S : ℝ) + 3 / (S : ℝ) = 6 / (S : ℝ) by ring]
      exact (div_le_div_iff_of_pos_right hS).mpr (by norm_num)
    linarith

private lemma taylor_sin_lt_cos_of_nat (p D : Nat) (hD : 0 < D)
    (hnat :
      p * D ^ 9 * 3628800 + p ^ 5 * D ^ 5 * 30240 + p ^ 9 * D * 10 +
        p ^ 2 * D ^ 8 * 1814400 + p ^ 6 * D ^ 4 * 5040 + p ^ 10 <
      D ^ 10 * 3628800 + p ^ 4 * D ^ 6 * 151200 + p ^ 8 * D ^ 2 * 90 +
        p ^ 3 * D ^ 7 * 604800 + p ^ 7 * D ^ 3 * 720) :
    let x : ℝ := (p : ℝ) / (D : ℝ)
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 <
      1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 := by
  intro x
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hden : (0 : ℝ) < (D : ℝ) ^ 10 * 3628800 := by positivity
  have hR : ((p * D ^ 9 * 3628800 + p ^ 5 * D ^ 5 * 30240 + p ^ 9 * D * 10 +
      p ^ 2 * D ^ 8 * 1814400 + p ^ 6 * D ^ 4 * 5040 + p ^ 10 : Nat) : ℝ) <
      ((D ^ 10 * 3628800 + p ^ 4 * D ^ 6 * 151200 + p ^ 8 * D ^ 2 * 90 +
      p ^ 3 * D ^ 7 * 604800 + p ^ 7 * D ^ 3 * 720 : Nat) : ℝ) := by exact_mod_cast hnat
  have hdiff : ((1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800) -
      (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880)) * ((D : ℝ) ^ 10 * 3628800) =
      ((D ^ 10 * 3628800 + p ^ 4 * D ^ 6 * 151200 + p ^ 8 * D ^ 2 * 90 +
        p ^ 3 * D ^ 7 * 604800 + p ^ 7 * D ^ 3 * 720 : Nat) : ℝ) -
      ((p * D ^ 9 * 3628800 + p ^ 5 * D ^ 5 * 30240 + p ^ 9 * D * 10 +
        p ^ 2 * D ^ 8 * 1814400 + p ^ 6 * D ^ 4 * 5040 + p ^ 10 : Nat) : ℝ) := by
    dsimp only [x]; push_cast; field_simp [hDpos.ne']; ring
  nlinarith

private lemma taylor_cos_lt_sin_of_nat (p D : Nat) (hD : 0 < D)
    (hnat :
      D ^ 11 * 39916800 + p ^ 4 * D ^ 7 * 1663200 + p ^ 8 * D ^ 3 * 990 +
        p ^ 3 * D ^ 8 * 6652800 + p ^ 7 * D ^ 4 * 7920 + p ^ 11 <
      p * D ^ 10 * 39916800 + p ^ 5 * D ^ 6 * 332640 + p ^ 9 * D ^ 2 * 110 +
        p ^ 2 * D ^ 9 * 19958400 + p ^ 6 * D ^ 5 * 55440) :
    let x : ℝ := (p : ℝ) / (D : ℝ)
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 <
      x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 := by
  intro x
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hden : (0 : ℝ) < (D : ℝ) ^ 11 * 39916800 := by positivity
  have hR : ((D ^ 11 * 39916800 + p ^ 4 * D ^ 7 * 1663200 + p ^ 8 * D ^ 3 * 990 +
      p ^ 3 * D ^ 8 * 6652800 + p ^ 7 * D ^ 4 * 7920 + p ^ 11 : Nat) : ℝ) <
      ((p * D ^ 10 * 39916800 + p ^ 5 * D ^ 6 * 332640 + p ^ 9 * D ^ 2 * 110 +
      p ^ 2 * D ^ 9 * 19958400 + p ^ 6 * D ^ 5 * 55440 : Nat) : ℝ) := by exact_mod_cast hnat
  have hdiff : ((x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800) -
      (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320)) * ((D : ℝ) ^ 11 * 39916800) =
      ((p * D ^ 10 * 39916800 + p ^ 5 * D ^ 6 * 332640 + p ^ 9 * D ^ 2 * 110 +
        p ^ 2 * D ^ 9 * 19958400 + p ^ 6 * D ^ 5 * 55440 : Nat) : ℝ) -
      ((D ^ 11 * 39916800 + p ^ 4 * D ^ 7 * 1663200 + p ^ 8 * D ^ 3 * 990 +
        p ^ 3 * D ^ 8 * 6652800 + p ^ 7 * D ^ 4 * 7920 + p ^ 11 : Nat) : ℝ) := by
    dsimp only [x]; push_cast; field_simp [hDpos.ne']; ring
  nlinarith

private lemma pi2_mid_tight : |(PI2_MID : ℝ) / S - Real.pi / 2| ≤ 8 / (S : ℝ) := by
  have hlo : (105414356 : ℝ) / S < Real.pi / 2 := by
    have hlt : Real.sin (((26353589 : Nat) : ℝ) / ((33554432 : Nat) : ℝ)) <
        Real.cos (((26353589 : Nat) : ℝ) / ((33554432 : Nat) : ℝ)) := by
      have hnum := taylor_sin_lt_cos_of_nat 26353589 33554432 (by decide) (by decide +kernel)
      have ht := sin_cos_taylor_Icc (x := ((26353589 : Nat) : ℝ) / ((33554432 : Nat) : ℝ))
        ⟨by norm_num, by norm_num⟩
      dsimp only at hnum ht
      exact lt_of_le_of_lt ht.2.1 (lt_of_lt_of_le hnum ht.2.2.1)
    have hx_eq : ((26353589 : Nat) : ℝ) / ((33554432 : Nat) : ℝ) = (105414356 : ℝ) / (2 * S) := by
      norm_num [S]
    have hx0 : (0 : ℝ) ≤ (105414356 : ℝ) / (2 * S) := by norm_num [S]
    have hx1 : (105414356 : ℝ) / (2 * S) ≤ 1 := by norm_num [S]
    rw [hx_eq] at hlt
    by_contra hge; push Not at hge
    have hge4 : Real.pi / 4 ≤ (105414356 : ℝ) / (2 * S) := by
      rw [show (105414356 : ℝ) / (2 * S) = ((105414356 : ℝ) / S) / 2 by ring]; linarith only [hge]
    have hpi3 := Real.pi_gt_three
    have hsin : Real.sin (Real.pi / 4) ≤ Real.sin ((105414356 : ℝ) / (2 * S)) :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith only [hpi3], by linarith only [hpi3]⟩
        ⟨by linarith only [hx0, hpi3], by linarith only [hx1, hpi3]⟩ hge4
    have hcos : Real.cos ((105414356 : ℝ) / (2 * S)) ≤ Real.cos (Real.pi / 4) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith only [hpi3], by linarith only [hpi3]⟩
        ⟨hx0, by linarith only [hx1, hpi3]⟩ hge4
    rw [Real.sin_pi_div_four] at hsin; rw [Real.cos_pi_div_four] at hcos
    linarith only [hlt, hsin, hcos]
  have hhi : Real.pi / 2 < (105414360 : ℝ) / S := by
    have hlt : Real.cos (((13176795 : Nat) : ℝ) / ((16777216 : Nat) : ℝ)) <
        Real.sin (((13176795 : Nat) : ℝ) / ((16777216 : Nat) : ℝ)) := by
      have hnum := taylor_cos_lt_sin_of_nat 13176795 16777216 (by decide) (by decide +kernel)
      have ht := sin_cos_taylor_Icc (x := ((13176795 : Nat) : ℝ) / ((16777216 : Nat) : ℝ))
        ⟨by norm_num, by norm_num⟩
      dsimp only at hnum ht
      exact lt_of_le_of_lt ht.2.2.2 (lt_of_lt_of_le hnum ht.1)
    have hx_eq : ((13176795 : Nat) : ℝ) / ((16777216 : Nat) : ℝ) = (105414360 : ℝ) / (2 * S) := by
      norm_num [S]
    have hx0 : (0 : ℝ) ≤ (105414360 : ℝ) / (2 * S) := by norm_num [S]
    have hx1 : (105414360 : ℝ) / (2 * S) ≤ 1 := by norm_num [S]
    rw [hx_eq] at hlt
    by_contra hge; push Not at hge
    have hle4 : (105414360 : ℝ) / (2 * S) ≤ Real.pi / 4 := by
      rw [show (105414360 : ℝ) / (2 * S) = ((105414360 : ℝ) / S) / 2 by ring]; linarith only [hge]
    have hpi3 := Real.pi_gt_three
    have hsin : Real.sin ((105414360 : ℝ) / (2 * S)) ≤ Real.sin (Real.pi / 4) :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith only [hx0, hpi3], by linarith only [hx1, hpi3]⟩
        ⟨by linarith only [hpi3], by linarith only [hpi3]⟩ hle4
    have hcos : Real.cos (Real.pi / 4) ≤ Real.cos ((105414360 : ℝ) / (2 * S)) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨hx0, by linarith only [hx1, hpi3]⟩
        ⟨by linarith only [hpi3], by linarith only [hpi3]⟩ hle4
    rw [Real.sin_pi_div_four] at hsin; rw [Real.cos_pi_div_four] at hcos
    linarith only [hlt, hsin, hcos]
  rw [abs_le]
  norm_num [PI2_MID, S] at hlo hhi ⊢
  constructor <;> linarith only [hlo, hhi]

private lemma sin_cos_add_nat_mul_pi_div_two (θ : ℝ) (q : Nat) :
    (match q % 4 with
     | 0 => (Real.sin θ, Real.cos θ)
     | 1 => (Real.cos θ, -Real.sin θ)
     | 2 => (-Real.sin θ, -Real.cos θ)
     | _ => (-Real.cos θ, Real.sin θ)) =
    (Real.sin (θ + (q : ℝ) * (Real.pi / 2)), Real.cos (θ + (q : ℝ) * (Real.pi / 2))) := by
  have hper : ∀ (φ : ℝ) (k : Nat),
      Real.sin (φ + (k : ℝ) * (2 * Real.pi)) = Real.sin φ ∧
      Real.cos (φ + (k : ℝ) * (2 * Real.pi)) = Real.cos φ :=
    fun φ k => ⟨Real.sin_add_nat_mul_two_pi φ k, Real.cos_add_nat_mul_two_pi φ k⟩
  have hdm : (q : ℝ) = 4 * ((q / 4 : Nat) : ℝ) + ((q % 4 : Nat) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod q 4).symm
  have hshift : θ + (q : ℝ) * (Real.pi / 2) =
      (θ + ((q % 4 : Nat) : ℝ) * (Real.pi / 2)) + ((q / 4 : Nat) : ℝ) * (2 * Real.pi) := by
    rw [hdm]; ring
  rw [hshift, (hper _ _).1, (hper _ _).2]
  have hlt : q % 4 < 4 := Nat.mod_lt q (by decide)
  match hm : q % 4 with
  | 0 => simp
  | 1 =>
    simp only [Nat.cast_one, one_mul, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
  | 2 =>
    have heq : θ + ((2 : Nat) : ℝ) * (Real.pi / 2) = θ + Real.pi := by push_cast; ring
    rw [heq, Real.sin_add_pi, Real.cos_add_pi]; rfl
  | 3 =>
    have heq : θ + ((3 : Nat) : ℝ) * (Real.pi / 2) = (θ + Real.pi) + Real.pi / 2 := by push_cast; ring
    rw [heq, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, Real.cos_add_pi, Real.sin_add_pi, neg_neg]; rfl
  | n + 4 => omega

private lemma scPosPt_quad (q sv cv : Nat) (θ rR : ℝ)
    (hsv : sv ≤ S) (hcv : cv ≤ S)
    (hsin_r : |(sv : ℝ) / S - Real.sin rR| ≤ 16 / (S : ℝ))
    (hcos_r : |(cv : ℝ) / S - Real.cos rR| ≤ 16 / (S : ℝ))
    (hsin_sh : |Real.sin (rR + (q : ℝ) * (Real.pi / 2)) - Real.sin θ| ≤ ((q * 17 : Nat) : ℝ) / (S : ℝ))
    (hcos_sh : |Real.cos (rR + (q : ℝ) * (Real.pi / 2)) - Real.cos θ| ≤ ((q * 17 : Nat) : ℝ) / (S : ℝ)) :
    B - S ≤ (scQuad (q % 4) sv cv).1 ∧ (scQuad (q % 4) sv cv).1 ≤ B + S ∧
    B - S ≤ (scQuad (q % 4) sv cv).2 ∧ (scQuad (q % 4) sv cv).2 ≤ B + S ∧
    |toReal (scQuad (q % 4) sv cv).1 - Real.sin θ| ≤ ((q * 17 + 16 : Nat) : ℝ) / (S : ℝ) ∧
    |toReal (scQuad (q % 4) sv cv).2 - Real.cos θ| ≤ ((q * 17 + 16 : Nat) : ℝ) / (S : ℝ) := by
  have hBS : S ≤ B := S_lt_B.le
  have hrot := sin_cos_add_nat_mul_pi_div_two rR q
  have hadd_err : 16 / (S : ℝ) + ((q * 17 : Nat) : ℝ) / (S : ℝ) = ((q * 17 + 16 : Nat) : ℝ) / (S : ℝ) := by
    push_cast; ring
  have hsv_leB : sv ≤ B := le_trans hsv hBS
  have hcv_leB : cv ≤ B := le_trans hcv hBS
  have hBS_add1 : B - S ≤ B + sv := le_trans (Nat.sub_le B S) (Nat.le_add_right B _)
  have hBS_add2 : B - S ≤ B + cv := le_trans (Nat.sub_le B S) (Nat.le_add_right B _)
  have hadd1_BS : B + sv ≤ B + S := Nat.add_le_add_left hsv B
  have hadd2_BS : B + cv ≤ B + S := Nat.add_le_add_left hcv B
  have hBS_sub1 : B - S ≤ B - sv := Nat.sub_le_sub_left hsv B
  have hBS_sub2 : B - S ≤ B - cv := Nat.sub_le_sub_left hcv B
  have hsub1_BS : B - sv ≤ B + S := le_trans (Nat.sub_le B _) (Nat.le_add_right B S)
  have hsub2_BS : B - cv ≤ B + S := le_trans (Nat.sub_le B _) (Nat.le_add_right B S)
  have htri : ∀ a b c e1 e2 : ℝ, |a - b| ≤ e1 → |b - c| ≤ e2 → |a - c| ≤ e1 + e2 := by
    intro a b c e1 e2 h1 h2
    have := abs_add_le (a - b) (b - c)
    rw [show (a - b) + (b - c) = a - c by ring] at this
    linarith only [this, h1, h2]
  have hneg_sin : |-((sv : ℝ) / S) - (-Real.sin rR)| ≤ 16 / (S : ℝ) := by
    rw [show -((sv : ℝ) / S) - -Real.sin rR = -((sv : ℝ) / S - Real.sin rR) by ring, abs_neg]; exact hsin_r
  have hneg_cos : |-((cv : ℝ) / S) - (-Real.cos rR)| ≤ 16 / (S : ℝ) := by
    rw [show -((cv : ℝ) / S) - -Real.cos rR = -((cv : ℝ) / S - Real.cos rR) by ring, abs_neg]; exact hcos_r
  have hlt4 : q % 4 < 4 := Nat.mod_lt q (by decide)
  have hq4 : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases hq4 with hm | hm | hm | hm
  · simp only [hm, scQuad] at hrot ⊢
    have hrot1 : Real.sin rR = Real.sin (rR + (q : ℝ) * (Real.pi / 2)) := congrArg Prod.fst hrot
    have hrot2 : Real.cos rR = Real.cos (rR + (q : ℝ) * (Real.pi / 2)) := congrArg Prod.snd hrot
    rw [← hrot1] at hsin_sh; rw [← hrot2] at hcos_sh
    refine ⟨hBS_add1, hadd1_BS, hBS_add2, hadd2_BS, ?_, ?_⟩
    · rw [toReal_B_add, ← hadd_err]; exact htri _ _ _ _ _ hsin_r hsin_sh
    · rw [toReal_B_add, ← hadd_err]; exact htri _ _ _ _ _ hcos_r hcos_sh
  · simp only [hm, scQuad] at hrot ⊢
    have hrot1 : Real.cos rR = Real.sin (rR + (q : ℝ) * (Real.pi / 2)) := congrArg Prod.fst hrot
    have hrot2 : -Real.sin rR = Real.cos (rR + (q : ℝ) * (Real.pi / 2)) := congrArg Prod.snd hrot
    rw [← hrot1] at hsin_sh; rw [← hrot2] at hcos_sh
    refine ⟨hBS_add2, hadd2_BS, hBS_sub1, hsub1_BS, ?_, ?_⟩
    · rw [toReal_B_add, ← hadd_err]; exact htri _ _ _ _ _ hcos_r hsin_sh
    · rw [toReal_B_sub hsv_leB, ← hadd_err]; exact htri _ _ _ _ _ hneg_sin hcos_sh
  · simp only [hm, scQuad] at hrot ⊢
    have hrot1 : -Real.sin rR = Real.sin (rR + (q : ℝ) * (Real.pi / 2)) := congrArg Prod.fst hrot
    have hrot2 : -Real.cos rR = Real.cos (rR + (q : ℝ) * (Real.pi / 2)) := congrArg Prod.snd hrot
    rw [← hrot1] at hsin_sh; rw [← hrot2] at hcos_sh
    refine ⟨hBS_sub1, hsub1_BS, hBS_sub2, hsub2_BS, ?_, ?_⟩
    · rw [toReal_B_sub hsv_leB, ← hadd_err]; exact htri _ _ _ _ _ hneg_sin hsin_sh
    · rw [toReal_B_sub hcv_leB, ← hadd_err]; exact htri _ _ _ _ _ hneg_cos hcos_sh
  · simp only [hm, scQuad] at hrot ⊢
    have hrot1 : -Real.cos rR = Real.sin (rR + (q : ℝ) * (Real.pi / 2)) := congrArg Prod.fst hrot
    have hrot2 : Real.sin rR = Real.cos (rR + (q : ℝ) * (Real.pi / 2)) := congrArg Prod.snd hrot
    rw [← hrot1] at hsin_sh; rw [← hrot2] at hcos_sh
    refine ⟨hBS_sub2, hsub2_BS, hBS_add1, hadd1_BS, ?_, ?_⟩
    · rw [toReal_B_sub hcv_leB, ← hadd_err]; exact htri _ _ _ _ _ hneg_cos hsin_sh
    · rw [toReal_B_add, ← hadd_err]; exact htri _ _ _ _ _ hsin_r hcos_sh

private lemma scPosPt_pair (r : Nat) (hr_lt : r < PI2_MID) :
    let pair := if Nat.ble r PI4_MID then scSmall r
                else let p := scSmall (PI2_MID - r); (p.2, p.1)
    pair.1 ≤ S ∧ pair.2 ≤ S ∧
    |(pair.1 : ℝ) / S - Real.sin ((r : ℝ) / S)| ≤ 16 / (S : ℝ) ∧
    |(pair.2 : ℝ) / S - Real.cos ((r : ℝ) / S)| ≤ 16 / (S : ℝ) := by
  have hS := S_pos
  dsimp only
  by_cases hle : r ≤ PI4_MID
  · simp only [ble_of_le hle, ↓reduceIte]
    have hsc := scSmall_sound hle
    refine ⟨hsc.1, hsc.2.1, le_trans hsc.2.2.1 ((div_le_div_iff_of_pos_right hS).mpr (by norm_num)),
      le_trans hsc.2.2.2 ((div_le_div_iff_of_pos_right hS).mpr (by norm_num))⟩
  · simp only [ble_of_not_le hle, Bool.false_eq_true, ↓reduceIte]
    have h24 : PI2_MID = PI4_MID + PI4_MID := by decide +kernel
    have hr' : PI2_MID - r ≤ PI4_MID :=
      Nat.sub_le_iff_le_add.mpr (by rw [h24]; exact Nat.add_le_add_left (le_of_not_ge hle) PI4_MID)
    have hsc := scSmall_sound hr'
    have harg_err : |((PI2_MID - r : Nat) : ℝ) / S - (Real.pi / 2 - (r : ℝ) / S)| ≤ 8 / (S : ℝ) := by
      rw [Nat.cast_sub hr_lt.le]
      have : ((PI2_MID : ℝ) - (r : ℝ)) / S - (Real.pi / 2 - (r : ℝ) / S) = (PI2_MID : ℝ) / S - Real.pi / 2 := by ring
      rw [this]; exact pi2_mid_tight
    have hsin_lip : |Real.cos (((PI2_MID - r : Nat) : ℝ) / S) - Real.sin ((r : ℝ) / S)| ≤ 8 / (S : ℝ) := by
      rw [← Real.cos_pi_div_two_sub ((r : ℝ) / S)]
      exact le_trans (Real.abs_cos_sub_cos_le _ _) harg_err
    have hcos_lip : |Real.sin (((PI2_MID - r : Nat) : ℝ) / S) - Real.cos ((r : ℝ) / S)| ≤ 8 / (S : ℝ) := by
      rw [← Real.sin_pi_div_two_sub ((r : ℝ) / S)]
      exact le_trans (Real.abs_sin_sub_sin_le _ _) harg_err
    refine ⟨hsc.2.1, hsc.1, ?_, ?_⟩
    · have h1 := abs_add_le (((scSmall (PI2_MID - r)).2 : ℝ) / S - Real.cos (((PI2_MID - r : Nat) : ℝ) / S))
        (Real.cos (((PI2_MID - r : Nat) : ℝ) / S) - Real.sin ((r : ℝ) / S))
      have heq : (((scSmall (PI2_MID - r)).2 : ℝ) / S - Real.cos (((PI2_MID - r : Nat) : ℝ) / S)) +
          (Real.cos (((PI2_MID - r : Nat) : ℝ) / S) - Real.sin ((r : ℝ) / S)) =
          ((scSmall (PI2_MID - r)).2 : ℝ) / S - Real.sin ((r : ℝ) / S) := by ring
      rw [heq] at h1
      have h16 : 8 / (S : ℝ) + 8 / (S : ℝ) = 16 / (S : ℝ) := by ring
      linarith only [h1, h16, hsc.2.2.2, hsin_lip]
    · have h1 := abs_add_le (((scSmall (PI2_MID - r)).1 : ℝ) / S - Real.sin (((PI2_MID - r : Nat) : ℝ) / S))
        (Real.sin (((PI2_MID - r : Nat) : ℝ) / S) - Real.cos ((r : ℝ) / S))
      have heq : (((scSmall (PI2_MID - r)).1 : ℝ) / S - Real.sin (((PI2_MID - r : Nat) : ℝ) / S)) +
          (Real.sin (((PI2_MID - r : Nat) : ℝ) / S) - Real.cos ((r : ℝ) / S)) =
          ((scSmall (PI2_MID - r)).1 : ℝ) / S - Real.cos ((r : ℝ) / S) := by ring
      rw [heq] at h1
      have h16 : 8 / (S : ℝ) + 8 / (S : ℝ) = 16 / (S : ℝ) := by ring
      linarith only [h1, h16, hsc.2.2.1, hcos_lip]

lemma scPosPt_sound (p : Nat) :
    B - S ≤ (scPosPt p).1 ∧ (scPosPt p).1 ≤ B + S ∧
    B - S ≤ (scPosPt p).2 ∧ (scPosPt p).2 ≤ B + S ∧
    |toReal (scPosPt p).1 - Real.sin ((p : ℝ) / S)| ≤ (((p / PI2_MID) * 17 + 16 : Nat) : ℝ) / (S : ℝ) ∧
    |toReal (scPosPt p).2 - Real.cos ((p : ℝ) / S)| ≤ (((p / PI2_MID) * 17 + 16 : Nat) : ℝ) / (S : ℝ) := by
  let q := p / PI2_MID
  let r := p - q * PI2_MID
  have hdm : q * PI2_MID + p % PI2_MID = p := by
    have := Nat.div_add_mod p PI2_MID; rw [mul_comm] at this; exact this
  have hlt_m := Nat.mod_lt p (by decide +kernel : 0 < PI2_MID)
  have hr_eq : r = p % PI2_MID := Nat.sub_eq_of_eq_add' hdm.symm
  have hr_lt : r < PI2_MID := hr_eq ▸ hlt_m
  have hp_eq : p = q * PI2_MID + r := hr_eq ▸ hdm.symm
  have hpair := scPosPt_pair r hr_lt
  have hshift_err : |(p : ℝ) / S - ((r : ℝ) / S + (q : ℝ) * (Real.pi / 2))| ≤ ((q * 17 : Nat) : ℝ) / (S : ℝ) := by
    have heq : (p : ℝ) / S - ((r : ℝ) / S + (q : ℝ) * (Real.pi / 2)) =
        (q : ℝ) * ((PI2_MID : ℝ) / S - Real.pi / 2) := by
      rw [hp_eq]; push_cast; ring
    rw [heq, abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
    calc (q : ℝ) * |(PI2_MID : ℝ) / S - Real.pi / 2|
        ≤ (q : ℝ) * (17 / (S : ℝ)) := mul_le_mul_of_nonneg_left pi2_mid_err (Nat.cast_nonneg q)
      _ = ((q * 17 : Nat) : ℝ) / (S : ℝ) := by push_cast; ring
  have hsin_sh : |Real.sin ((r : ℝ) / S + (q : ℝ) * (Real.pi / 2)) - Real.sin ((p : ℝ) / S)| ≤
      ((q * 17 : Nat) : ℝ) / (S : ℝ) := by
    rw [abs_sub_comm]; exact le_trans (Real.abs_sin_sub_sin_le _ _) hshift_err
  have hcos_sh : |Real.cos ((r : ℝ) / S + (q : ℝ) * (Real.pi / 2)) - Real.cos ((p : ℝ) / S)| ≤
      ((q * 17 : Nat) : ℝ) / (S : ℝ) := by
    rw [abs_sub_comm]; exact le_trans (Real.abs_cos_sub_cos_le _ _) hshift_err
  exact scPosPt_quad q _ _ ((p : ℝ) / S) ((r : ℝ) / S)
    hpair.1 hpair.2.1 hpair.2.2.1 hpair.2.2.2 hsin_sh hcos_sh

lemma iSinCosPos_sound {x : ℝ} {iv : Iv} (hx : InIv x iv) (h0 : B ≤ iv.lo) :
    InIvB (Real.sin x) (iSinCosPos iv).1 S ∧ InIvB (Real.cos x) (iSinCosPos iv).2 S := by
  have hle : iv.lo ≤ iv.hi := hx.lo_le_hi
  have hS := S_pos
  have hBS : S ≤ B := S_lt_B.le
  dsimp only [iSinCosPos]
  set mid := (iv.lo + iv.hi) / 2
  set half := (iv.hi - iv.lo + 1) / 2
  set p := mid - B
  set q := p / PI2_MID
  set rad := half + q * 17 + 16
  have hB_mid : B ≤ mid := by dsimp only [mid]; omega
  have hmid_eq : toReal mid = (p : ℝ) / S := by
    rw [show mid = B + p by omega, toReal_B_add]
  have hx_mid : |x - (p : ℝ) / S| ≤ (half : ℝ) / (S : ℝ) := by
    rw [← hmid_eq, abs_le]
    have h1 : iv.lo ≤ mid := by dsimp only [mid]; omega
    have h2 : mid ≤ iv.hi := by dsimp only [mid]; omega
    have h3 : mid - iv.lo ≤ half := by dsimp only [mid, half]; omega
    have h4 : iv.hi - mid ≤ half := by dsimp only [mid, half]; omega
    have hx1 := hx.1; have hx2 := hx.2
    dsimp only [toReal] at hx1 hx2 ⊢
    have h3R : ((mid : ℝ) - (iv.lo : ℝ)) / S ≤ (half : ℝ) / S := by
      have hm1 : (mid : ℝ) ≤ (iv.lo : ℝ) + (half : ℝ) := by exact_mod_cast (by omega : mid ≤ iv.lo + half)
      exact (div_le_div_iff_of_pos_right hS).mpr (by linarith)
    have h4R : ((iv.hi : ℝ) - (mid : ℝ)) / S ≤ (half : ℝ) / S := by
      have hm2 : (iv.hi : ℝ) ≤ (mid : ℝ) + (half : ℝ) := by exact_mod_cast (by omega : iv.hi ≤ mid + half)
      exact (div_le_div_iff_of_pos_right hS).mpr (by linarith)
    have hsub1 : ((mid : ℝ) - (B : ℝ)) / S - ((iv.lo : ℝ) - (B : ℝ)) / S = ((mid : ℝ) - (iv.lo : ℝ)) / S := by ring
    have hsub2 : ((iv.hi : ℝ) - (B : ℝ)) / S - ((mid : ℝ) - (B : ℝ)) / S = ((iv.hi : ℝ) - (mid : ℝ)) / S := by ring
    constructor <;> linarith
  have hsc := scPosPt_sound p
  -- Helper for clamping [sm - rad, sm + rad] to [B - S, B + S]
  have hclamp : ∀ (val : ℝ) (sm : Nat), -1 ≤ val → val ≤ 1 →
      |toReal sm - val| ≤ (rad : ℝ) / (S : ℝ) →
      InIvB val ⟨oMax (B - S) (sm - rad), oMin (B + S) (sm + rad)⟩ S := by
    intro val sm hv1 hv2 herr
    rw [oMax_eq_max, oMin_eq_min]
    refine ⟨le_max_left _ _, min_le_left _ _, ?_, ?_⟩
    · by_cases h1 : B - S ≤ sm - rad
      · rw [max_eq_right h1]
        have hrad_le : rad ≤ sm := by
          by_contra hgt; push Not at hgt
          have h0 : sm - rad = 0 := Nat.sub_eq_zero_of_le hgt.le
          rw [h0] at h1
          exact absurd (lt_of_lt_of_le (Nat.sub_pos_of_lt S_lt_B) h1) (Nat.lt_irrefl 0)
        have hsub : toReal (sm - rad) = toReal sm - (rad : ℝ) / S := by
          dsimp only [toReal]; rw [Nat.cast_sub hrad_le]; ring
        rw [hsub]; linarith [(abs_le.mp herr).2]
      · rw [max_eq_left (le_of_not_ge h1), toReal_B_sub hBS, div_self hS.ne']; linarith
    · by_cases h2 : sm + rad ≤ B + S
      · rw [min_eq_right h2]
        have hadd : toReal (sm + rad) = toReal sm + (rad : ℝ) / S := by
          dsimp only [toReal]; push_cast; ring
        rw [hadd]; linarith [(abs_le.mp herr).1]
      · rw [min_eq_left (le_of_not_ge h2), toReal_B_add, div_self hS.ne']; linarith
  have hrad_eq : ((q * 17 + 16 : Nat) : ℝ) / S + (half : ℝ) / S = (rad : ℝ) / S := by
    dsimp only [rad]; push_cast; ring
  constructor
  · apply hclamp (Real.sin x) (scPosPt p).1 (Real.neg_one_le_sin x) (Real.sin_le_one x)
    have hlip : |Real.sin ((p : ℝ) / S) - Real.sin x| ≤ (half : ℝ) / S := by
      rw [abs_sub_comm]; exact le_trans (Real.abs_sin_sub_sin_le _ _) hx_mid
    have ht := abs_add_le (toReal (scPosPt p).1 - Real.sin ((p : ℝ) / S)) (Real.sin ((p : ℝ) / S) - Real.sin x)
    rw [show (toReal (scPosPt p).1 - Real.sin ((p : ℝ) / S)) + (Real.sin ((p : ℝ) / S) - Real.sin x) =
      toReal (scPosPt p).1 - Real.sin x by ring] at ht
    linarith [hsc.2.2.2.2.1, hlip, hrad_eq]
  · apply hclamp (Real.cos x) (scPosPt p).2 (Real.neg_one_le_cos x) (Real.cos_le_one x)
    have hlip : |Real.cos ((p : ℝ) / S) - Real.cos x| ≤ (half : ℝ) / S := by
      rw [abs_sub_comm]; exact le_trans (Real.abs_cos_sub_cos_le _ _) hx_mid
    have ht := abs_add_le (toReal (scPosPt p).2 - Real.cos ((p : ℝ) / S)) (Real.cos ((p : ℝ) / S) - Real.cos x)
    rw [show (toReal (scPosPt p).2 - Real.cos ((p : ℝ) / S)) + (Real.cos ((p : ℝ) / S) - Real.cos x) =
      toReal (scPosPt p).2 - Real.cos x by ring] at ht
    linarith [hsc.2.2.2.2.2, hlip, hrad_eq]


/-! #### Factorized Integrand Enclosures `evalA`, `evalB` -/

def thIv : Iv := ⟨B + TH_LO, B + TH_HI⟩
def cthIv : Iv := ⟨B + CTH_LO, B + CTH_HI⟩

lemma thIv_sound : InIvB (Real.pi / 6) thIv S := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · dsimp only [thIv]; rw [toReal_B_add]; exact th_bounds.1
  · dsimp only [thIv]; rw [toReal_B_add]; exact th_bounds.2

lemma cthIv_sound : InIvB (Real.sqrt 3 / 2) cthIv S := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · dsimp only [cthIv]; rw [toReal_B_add]; exact cth_bounds.1
  · dsimp only [cthIv]; rw [toReal_B_add]; exact cth_bounds.2

def evalA (a sp cp : Iv) (s : Nat) (r : Iv) : Iv × Iv :=
  let ra := iExp (iPosPtMul a s)
  let u := iPosMul ra cp
  let v := iPosMul ra sp
  let eu := iExp (iNeg u)
  let scv := iSinCosPos v
  let sv := scv.1; let cv := scv.2
  let w1 := iAdd ⟨B + S, B + S⟩ (iPosLMul a (iSub (iPosPtMul u s) (iPosMul v thIv)))
  let w2 := iPosLMul a (iAdd (iPosMul u thIv) (iPosPtMul v s))
  let p1 := iAdd (iMul w1 cv) (iMul w2 sv)
  let p2 := iSub (iMul w2 cv) (iMul w1 sv)
  let q1 := iSub (iPosLMul cthIv p1) (iHalf p2)
  let q2 := iAdd (iHalf p1) (iPosLMul cthIv p2)
  let reu := iPosMul r eu
  (iPosLMul reu q1, iPosLMul reu q2)

def evalB (t : Iv) (r : Iv) : Iv × Iv :=
  let tr := iPosMul t r
  let trHalf : Iv := ⟨B + (tr.lo - B) / 2, B + (tr.hi - B + 1) / 2⟩
  let eb := iExp (iNeg trHalf)
  let scb := iSinCosPos (iPosMul tr cthIv)
  let sb := scb.1; let cb := scb.2
  (iPosLMul eb cb, iPosLMul eb sb)

lemma evalA_sound {α : ℝ} {a sp cp : Iv} {s : Nat} {r : Iv}
    (ha : InIvB α a (2 * S)) (ha0 : B ≤ a.lo)
    (hsp : InIvB (Real.sin (α * (Real.pi / 6))) sp S) (hsp0 : B ≤ sp.lo)
    (hcp : InIvB (Real.cos (α * (Real.pi / 6))) cp S) (hcp0 : B ≤ cp.lo)
    (hs_lo : B - 10 * S ≤ s) (hs_hi : s ≤ B + 4 * S)
    (hr : InIvB (Real.exp (toReal s)) r (100 * S)) (hr0 : B ≤ r.lo) :
    InIvB (A6c α (toReal s)).re (evalA a sp cp s r).1 (100000000 * S) ∧
    InIvB (A6c α (toReal s)).im (evalA a sp cp s r).2 (100000000 * S) := by
  set sr := toReal s
  have hs_hi10 : s ≤ B + 10 * S := le_trans hs_hi (Nat.add_le_add_left (by decide +kernel : 4 * S ≤ 10 * S) B)
  have h10S_leB : 10 * S ≤ B := by decide +kernel
  -- 1. as_iv = iPosPtMul a s
  have has_iv := iPosPtMul_sound ha ha0 hs_lo hs_hi10 h10S_leB (by decide +kernel)
  have has_hi : (iPosPtMul a s).hi ≤ B + 8 * S := by
    dsimp only [iPosPtMul]
    by_cases h1 : B ≤ s
    · simp only [ble_of_le h1, ↓reduceIte]
      have h1a : a.hi - B ≤ 2 * S := by have := ha.2.1; omega
      have h1s : s - B ≤ 4 * S := by omega
      have hpm : pMulHi (a.hi - B) (s - B) ≤ 8 * S :=
        le_trans (pMulHi_mono h1a h1s) (by decide +kernel)
      exact Nat.add_le_add_left hpm B
    · simp only [ble_of_not_le h1, Bool.false_eq_true, ↓reduceIte]
      exact le_trans (Nat.sub_le B _) (Nat.le_add_right B _)
  -- 2. ra = iExp (iPosPtMul a s)
  have hra_raw := iExp_sound has_iv.2.2 has_hi
  have hra : InIvB (Real.exp (α * sr)) (iExp (iPosPtMul a s)) (6144 * S) :=
    hra_raw.mono (by decide +kernel)
  have hra0 : B ≤ (iExp (iPosPtMul a s)).lo := expPtLo_ge_B _
  -- 3. u, v
  have hu : InIvB (Real.exp (α * sr) * Real.cos (α * (Real.pi / 6))) (iPosMul (iExp (iPosPtMul a s)) cp) (6144 * S) :=
    (iPosMul_sound hra hcp hra0 hcp0).mono (by decide +kernel)
  have hu0 : B ≤ (iPosMul (iExp (iPosPtMul a s)) cp).lo := by dsimp [iPosMul]; exact Nat.le_add_right B _
  have hv : InIvB (Real.exp (α * sr) * Real.sin (α * (Real.pi / 6))) (iPosMul (iExp (iPosPtMul a s)) sp) (6144 * S) :=
    (iPosMul_sound hra hsp hra0 hsp0).mono (by decide +kernel)
  have hv0 : B ≤ (iPosMul (iExp (iPosPtMul a s)) sp).lo := by dsimp [iPosMul]; exact Nat.le_add_right B _
  -- 4. eu = iExp (iNeg u)
  have hnu := iNeg_sound hu (by decide +kernel)
  have hnu_hi : (iNeg (iPosMul (iExp (iPosPtMul a s)) cp)).hi ≤ B := by
    dsimp only [iNeg, oNeg]; omega
  have heu : InIvB (Real.exp (-(Real.exp (α * sr) * Real.cos (α * (Real.pi / 6)))))
      (iExp (iNeg (iPosMul (iExp (iPosPtMul a s)) cp))) (2 * S) :=
    iExp_sound_nonpos hnu.2.2 hnu_hi
  have heu0 : B ≤ (iExp (iNeg (iPosMul (iExp (iPosPtMul a s)) cp))).lo := expPtLo_ge_B _
  -- 5. (sv, cv) = iSinCosPos v
  have hscv := iSinCosPos_sound hv.2.2 hv0
  -- 6. w1, w2
  set u_r := Real.exp (α * sr) * Real.cos (α * (Real.pi / 6))
  set v_r := Real.exp (α * sr) * Real.sin (α * (Real.pi / 6))
  have hus : InIvB (u_r * sr) (iPosPtMul (iPosMul (iExp (iPosPtMul a s)) cp) s) (61440 * S) :=
    (iPosPtMul_sound hu hu0 hs_lo hs_hi10 h10S_leB (by decide +kernel)).mono (by decide +kernel)
  have hvth : InIvB (v_r * (Real.pi / 6)) (iPosMul (iPosMul (iExp (iPosPtMul a s)) sp) thIv) (6144 * S) :=
    (iPosMul_sound hv thIv_sound hv0 (by dsimp [thIv]; exact Nat.le_add_right B _)).mono (by decide +kernel)
  have hsub1 := iSub_sound hus hvth (by decide +kernel)
  have hmul1 : InIvB (α * (u_r * sr - v_r * (Real.pi / 6)))
      (iPosLMul a (iSub (iPosPtMul (iPosMul (iExp (iPosPtMul a s)) cp) s)
        (iPosMul (iPosMul (iExp (iPosPtMul a s)) sp) thIv))) (135168 * S) :=
    (iPosLMul_sound ha hsub1 ha0 (by decide +kernel) (by decide +kernel)).mono (by decide +kernel)
  have hone : InIvB (1 : ℝ) ⟨B + S, B + S⟩ S :=
    ⟨by decide +kernel, le_refl _, by dsimp; rw [toReal_B_add, div_self S_pos.ne'], by dsimp; rw [toReal_B_add, div_self S_pos.ne']⟩
  have hw1 : InIvB (1 + α * (u_r * sr - v_r * (Real.pi / 6)))
      (iAdd ⟨B + S, B + S⟩ (iPosLMul a (iSub (iPosPtMul (iPosMul (iExp (iPosPtMul a s)) cp) s)
        (iPosMul (iPosMul (iExp (iPosPtMul a s)) sp) thIv)))) (140000 * S) :=
    (iAdd_sound hone hmul1 (by decide +kernel)).mono (by decide +kernel)
  have huth : InIvB (u_r * (Real.pi / 6)) (iPosMul (iPosMul (iExp (iPosPtMul a s)) cp) thIv) (6144 * S) :=
    (iPosMul_sound hu thIv_sound hu0 (by dsimp [thIv]; exact Nat.le_add_right B _)).mono (by decide +kernel)
  have hvs : InIvB (v_r * sr) (iPosPtMul (iPosMul (iExp (iPosPtMul a s)) sp) s) (61440 * S) :=
    (iPosPtMul_sound hv hv0 hs_lo hs_hi10 h10S_leB (by decide +kernel)).mono (by decide +kernel)
  have hadd2 := iAdd_sound huth hvs (by decide +kernel)
  have hw2 : InIvB (α * (u_r * (Real.pi / 6) + v_r * sr))
      (iPosLMul a (iAdd (iPosMul (iPosMul (iExp (iPosPtMul a s)) cp) thIv)
        (iPosPtMul (iPosMul (iExp (iPosPtMul a s)) sp) s))) (140000 * S) :=
    (iPosLMul_sound ha hadd2 ha0 (by decide +kernel) (by decide +kernel)).mono (by decide +kernel)
  -- 7. p1, p2
  set w1_r := 1 + α * (u_r * sr - v_r * (Real.pi / 6))
  set w2_r := α * (u_r * (Real.pi / 6) + v_r * sr)
  have hm11 := (iMul_sound hw1 hscv.2 (by decide +kernel) (by decide +kernel) (by decide +kernel)).mono (by decide +kernel : pMulHi (140000 * S) S ≤ 140000 * S)
  have hm22 := (iMul_sound hw2 hscv.1 (by decide +kernel) (by decide +kernel) (by decide +kernel)).mono (by decide +kernel : pMulHi (140000 * S) S ≤ 140000 * S)
  have hm21 := (iMul_sound hw2 hscv.2 (by decide +kernel) (by decide +kernel) (by decide +kernel)).mono (by decide +kernel : pMulHi (140000 * S) S ≤ 140000 * S)
  have hm12 := (iMul_sound hw1 hscv.1 (by decide +kernel) (by decide +kernel) (by decide +kernel)).mono (by decide +kernel : pMulHi (140000 * S) S ≤ 140000 * S)
  have hp1 := (iAdd_sound hm11 hm22 (by decide +kernel)).mono (by decide +kernel : 140000 * S + 140000 * S ≤ 280000 * S)
  have hp2 := (iSub_sound hm21 hm12 (by decide +kernel)).mono (by decide +kernel : 140000 * S + 140000 * S ≤ 280000 * S)
  -- 8. q1, q2
  have hcth0 : B ≤ cthIv.lo := by dsimp [cthIv]; exact Nat.le_add_right B _
  have hcp1 := (iPosLMul_sound cthIv_sound hp1 hcth0 (by decide +kernel) (by decide +kernel)).mono (by decide +kernel : pMulHi S (280000 * S) ≤ 280000 * S)
  have hcp2 := (iPosLMul_sound cthIv_sound hp2 hcth0 (by decide +kernel) (by decide +kernel)).mono (by decide +kernel : pMulHi S (280000 * S) ≤ 280000 * S)
  have hhp1 := (iHalf_sound hp1 (by decide +kernel)).mono (by decide +kernel : 280000 * S / 2 + 1 ≤ 150000 * S)
  have hhp2 := (iHalf_sound hp2 (by decide +kernel)).mono (by decide +kernel : 280000 * S / 2 + 1 ≤ 150000 * S)
  have hq1 := (iSub_sound hcp1 hhp2 (by decide +kernel)).mono (by decide +kernel : 280000 * S + 150000 * S ≤ 500000 * S)
  have hq2 := (iAdd_sound hhp1 hcp2 (by decide +kernel)).mono (by decide +kernel : 150000 * S + 280000 * S ≤ 500000 * S)
  -- 9. reu and final output
  have hreu := (iPosMul_sound hr heu hr0 heu0).mono (by decide +kernel : pMulHi (100 * S) (2 * S) ≤ 200 * S)
  have hreu0 : B ≤ (iPosMul r (iExp (iNeg (iPosMul (iExp (iPosPtMul a s)) cp)))).lo := by
    dsimp [iPosMul]; exact Nat.le_add_right B _
  have hout1 := (iPosLMul_sound hreu hq1 hreu0 (by decide +kernel) (by decide +kernel)).mono
    (by decide +kernel : pMulHi (200 * S) (500000 * S) ≤ 100000000 * S)
  have hout2 := (iPosLMul_sound hreu hq2 hreu0 (by decide +kernel) (by decide +kernel)).mono
    (by decide +kernel : pMulHi (200 * S) (500000 * S) ≤ 100000000 * S)
  have hre : (A6c α sr).re = Real.exp sr * Real.exp (-u_r) *
      ((Real.sqrt 3 / 2) * (w1_r * Real.cos v_r + w2_r * Real.sin v_r) -
        (w2_r * Real.cos v_r - w1_r * Real.sin v_r) / 2) := by
    dsimp only [A6c, u_r, v_r, w1_r, w2_r]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self, add_zero]
  have him : (A6c α sr).im = Real.exp sr * Real.exp (-u_r) *
      ((w1_r * Real.cos v_r + w2_r * Real.sin v_r) / 2 +
        (Real.sqrt 3 / 2) * (w2_r * Real.cos v_r - w1_r * Real.sin v_r)) := by
    dsimp only [A6c, u_r, v_r, w1_r, w2_r]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
  dsimp only [evalA]
  exact ⟨by rw [hre]; exact hout1, by rw [him]; exact hout2⟩

lemma evalB_sound {t_r s_r : ℝ} {t r : Iv}
    (ht : InIvB t_r t (10 * S)) (ht0 : B ≤ t.lo)
    (hr : InIvB (Real.exp s_r) r (100 * S)) (hr0 : B ≤ r.lo) :
    InIvB (B6c t_r s_r).re (evalB t r).1 (2 * S) ∧
    InIvB (B6c t_r s_r).im (evalB t r).2 (2 * S) := by
  have htr := (iPosMul_sound ht hr ht0 hr0).mono (by decide +kernel : pMulHi (10 * S) (100 * S) ≤ 1000 * S)
  have htr0 : B ≤ (iPosMul t r).lo := by dsimp [iPosMul]; exact Nat.le_add_right B _
  have htr_hi0 : B ≤ (iPosMul t r).hi := le_trans htr0 htr.2.2.lo_le_hi
  have hhalf_eq : (⟨B + ((iPosMul t r).lo - B) / 2, B + ((iPosMul t r).hi - B + 1) / 2⟩ : Iv) = iHalf (iPosMul t r) := by
    dsimp only [iHalf]
    simp only [ble_of_le htr0, ble_of_le htr_hi0, ↓reduceIte]
  have htrh := (iHalf_sound htr (by decide +kernel)).mono (by decide +kernel : 1000 * S / 2 + 1 ≤ 501 * S)
  rw [← hhalf_eq] at htrh
  have htrh0 : B ≤ (⟨B + ((iPosMul t r).lo - B) / 2, B + ((iPosMul t r).hi - B + 1) / 2⟩ : Iv).lo :=
    Nat.le_add_right B _
  have hntrh := iNeg_sound htrh (by decide +kernel)
  have hntrh_hi : (iNeg ⟨B + ((iPosMul t r).lo - B) / 2, B + ((iPosMul t r).hi - B + 1) / 2⟩).hi ≤ B := by
    dsimp only [iNeg, oNeg]; omega
  have heb := iExp_sound_nonpos hntrh.2.2 hntrh_hi
  have heb0 : B ≤ (iExp (iNeg ⟨B + ((iPosMul t r).lo - B) / 2, B + ((iPosMul t r).hi - B + 1) / 2⟩)).lo :=
    expPtLo_ge_B _
  have htrc := iPosMul_sound htr cthIv_sound htr0 (by dsimp [cthIv]; exact Nat.le_add_right B _)
  have htrc0 : B ≤ (iPosMul (iPosMul t r) cthIv).lo := by dsimp [iPosMul]; exact Nat.le_add_right B _
  have hscb := iSinCosPos_sound htrc.2.2 htrc0
  have hout1 := (iPosLMul_sound heb hscb.2 heb0 (by decide +kernel) (by decide +kernel)).mono
    (by decide +kernel : pMulHi (2 * S) S ≤ 2 * S)
  have hout2 := (iPosLMul_sound heb hscb.1 heb0 (by decide +kernel) (by decide +kernel)).mono
    (by decide +kernel : pMulHi (2 * S) S ≤ 2 * S)
  have hre : (B6c t_r s_r).re = Real.exp (-(t_r * Real.exp s_r / 2)) * Real.cos (t_r * Real.exp s_r * (Real.sqrt 3 / 2)) := by
    dsimp only [B6c]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self, add_zero]
  have him : (B6c t_r s_r).im = Real.exp (-(t_r * Real.exp s_r / 2)) * Real.sin (t_r * Real.exp s_r * (Real.sqrt 3 / 2)) := by
    dsimp only [B6c]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
  dsimp only [evalB]
  exact ⟨by rw [hre]; exact hout1, by rw [him]; exact hout2⟩

/-! #### Midpoint Error `segErrHi`, Tail Error `tailErrHi`, and Dot Product `dotLoLoop` -/

def segErrHi (a_iv : Iv) (cp_lo_u : Nat) (t_iv : Iv) (s0 s1 : Nat) : Nat :=
  let h := s1 - s0
  let a0 := a_iv.lo - B; let a1 := a_iv.hi - B
  let t0 := t_iv.lo - B; let t1 := t_iv.hi - B
  let s_abs := oMax (oAbs s0) (oAbs s1)
  let Lb := s_abs + TH_HI
  let r1 := expPtHi s1 - B; let r0 := expPtLo s0 - B
  let as_hi := if Nat.ble B s1 then B + pMulHi a1 (s1 - B) else B - pMulLo a0 (B - s1)
  let as_lo := if Nat.ble B s0 then B + pMulLo a0 (s0 - B) else B - pMulHi a1 (B - s0)
  let Ra := expPtHi as_hi - B; let ra_min := expPtLo as_lo - B
  let Tb := pMulHi t1 r1
  let aRa := pMulHi a1 Ra; let a2Ra := pMulHi a1 aRa; let aLb := pMulHi a1 Lb
  let Q := S + pMulHi aRa Lb
  let DQ := pMulHi aRa (aLb + S)
  let D2Q := pMulHi a2Ra (aLb + 2 * S)
  let M := S + aRa + Tb; let DM := a2Ra + Tb
  let P2 := D2Q + 2 * pMulHi DQ M + pMulHi Q (DM + pMulHi M M)
  let u_min := pMulLo ra_min cp_lo_u
  let tr_min := pMulLo t0 r0 / 2
  let E_max := expPtHi (s1 - u_min - tr_min) - B
  let F2 := pMulHi P2 E_max
  let h2 := pMulHi h h; let h3 := pMulHi h2 h
  (h3 * F2 + 24 * S - 1) / (24 * S)

def tailErrHi (t0_o A_s B_s : Nat) : Nat :=
  let t0 := t0_o - B
  let eA := expPtHi A_s - B
  let e2A := expPtHi (2 * A_s - B) - B
  let negA := B - A_s
  let left := eA + pMulHi (negA + 3 * S / 2) e2A
  let rate := 7 * S / 16 + t0 / 2
  let R := expPtLo B_s - B
  let rateR := pMulLo rate R
  let eR := expPtHi (B - rateR) - B
  let right := (2049 * S * eR + rate - 1) / rate
  left + right

def sumSegErr (a_iv : Iv) (cp_lo_u : Nat) (tb : Iv) : List (Nat × Nat) → Nat → Nat
  | [], acc => acc
  | (s0, s1) :: rest, acc => sumSegErr a_iv cp_lo_u tb rest (acc + segErrHi a_iv cp_lo_u tb s0 s1)

def dotLoLoop : List (Iv × Iv) → List (Iv × Iv) → List (Nat × Nat) → Nat → Nat
  | (a1, a2) :: as, (b1, b2) :: bs, (s0, s1) :: ss, acc =>
    let h := s1 - s0
    let lo := (iSub (iMul a1 b1) (iMul a2 b2)).lo
    if Nat.ble B lo then
      dotLoLoop as bs ss (acc + pMulLo h (lo - B))
    else
      let d := pMulHi h (B - lo)
      if Nat.ble d acc then dotLoLoop as bs ss (acc - d) else 0
  | _, _, _, acc => acc

lemma oAbs_sound (s : Nat) : |toReal s| = ((oAbs s : Nat) : ℝ) / (S : ℝ) := by
  dsimp only [oAbs, toReal]
  by_cases h : B ≤ s
  · simp only [ble_of_le h, ↓reduceIte]
    have hR : (B : ℝ) ≤ (s : ℝ) := by exact_mod_cast h
    rw [abs_of_nonneg (div_nonneg (by linarith) S_pos.le), Nat.cast_sub h]
  · simp only [ble_of_not_le h, Bool.false_eq_true, ↓reduceIte]
    have hle : s ≤ B := le_of_not_ge h
    have hR : (s : ℝ) ≤ (B : ℝ) := by exact_mod_cast hle
    rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) S_pos.le), Nat.cast_sub hle]; ring

lemma toReal_sub_nat_ge (a b : Nat) : toReal a - (b : ℝ) / (S : ℝ) ≤ toReal (a - b) := by
  dsimp only [toReal]
  have hS := S_pos
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h]; exact le_of_eq (by ring)
  · have h0 : a - b = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge h)
    rw [h0]; simp only [Nat.cast_zero]
    have hR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast le_of_not_ge h
    rw [show ((a : ℝ) - (B : ℝ)) / S - (b : ℝ) / S = ((a : ℝ) - (b : ℝ) - (B : ℝ)) / S by ring]
    exact (div_le_div_iff_of_pos_right hS).mpr (by linarith)

lemma segErrHi_sound {t α : ℝ} {a_iv t_iv : Iv} {cp_lo_u s0 s1 : Nat}
    (hs_le : s0 ≤ s1) (hs0_b : B - 10 * S ≤ s0) (_hs1_b : s1 ≤ B + 4 * S)
    (ha : InIv α a_iv) (ha_lo : B + S ≤ a_iv.lo) (ha_hi : a_iv.hi ≤ B + 2 * S)
    (hcp : ((cp_lo_u : ℝ) / S) ≤ Real.cos (α * (Real.pi / 6)))
    (ht : InIv t t_iv) (ht_lo : B ≤ t_iv.lo) :
    |(∫ s in Ioc (toReal s0) (toReal s1), k6 t α s) -
      (toReal s1 - toReal s0) * k6 t α ((toReal s0 + toReal s1) / 2)| ≤
      ((segErrHi a_iv cp_lo_u t_iv s0 s1 : Nat) : ℝ) / (S : ℝ) := by
  have hS := S_pos
  dsimp only [segErrHi]
  set h := s1 - s0
  set a0 := a_iv.lo - B; set a1 := a_iv.hi - B
  set t0 := t_iv.lo - B; set t1 := t_iv.hi - B
  set s_abs := oMax (oAbs s0) (oAbs s1)
  set Lb := s_abs + TH_HI
  set r1 := expPtHi s1 - B; set r0 := expPtLo s0 - B
  set as_hi := if Nat.ble B s1 then B + pMulHi a1 (s1 - B) else B - pMulLo a0 (B - s1)
  set as_lo := if Nat.ble B s0 then B + pMulLo a0 (s0 - B) else B - pMulHi a1 (B - s0)
  set Ra := expPtHi as_hi - B; set ra_min := expPtLo as_lo - B
  set Tb := pMulHi t1 r1
  set aRa := pMulHi a1 Ra; set a2Ra := pMulHi a1 aRa; set aLb := pMulHi a1 Lb
  set Q := S + pMulHi aRa Lb
  set DQ := pMulHi aRa (aLb + S)
  set D2Q := pMulHi a2Ra (aLb + 2 * S)
  set M := S + aRa + Tb; set DM := a2Ra + Tb
  set P2 := D2Q + 2 * pMulHi DQ M + pMulHi Q (DM + pMulHi M M)
  set u_min := pMulLo ra_min cp_lo_u
  set tr_min := pMulLo t0 r0 / 2
  set E_max := expPtHi (s1 - u_min - tr_min) - B
  set F2 := pMulHi P2 E_max
  set h2 := pMulHi h h; set h3 := pMulHi h2 h
  have ha_lh := ha.lo_le_hi; have ht_lh := ht.lo_le_hi
  have ha0_le : ((a0 : ℝ) / S) ≤ α := by
    have h1 := ha.1; rwa [show a_iv.lo = B + a0 by dsimp [a0]; omega, toReal_B_add] at h1
  have ha1_ge : α ≤ ((a1 : ℝ) / S) := by
    have h1 := ha.2; rwa [show a_iv.hi = B + a1 by dsimp [a1]; omega, toReal_B_add] at h1
  have hα_pos : 0 < α := by
    have hS_le : S ≤ a0 := by dsimp [a0]; omega
    have h1_le : (1 : ℝ) ≤ (a0 : ℝ) / S := by
      rw [← div_self hS.ne']; exact (div_le_div_iff_of_pos_right hS).mpr (by exact_mod_cast hS_le)
    linarith
  have ht0_le : ((t0 : ℝ) / S) ≤ t := by
    have h1 := ht.1; rwa [show t_iv.lo = B + t0 by dsimp [t0]; omega, toReal_B_add] at h1
  have ht1_ge : t ≤ ((t1 : ℝ) / S) := by
    have h1 := ht.2; rwa [show t_iv.hi = B + t1 by dsimp [t1]; omega, toReal_B_add] at h1
  have ht_nn : 0 ≤ t := le_trans (nat_div_S_nonneg t0) ht0_le
  -- Real bounds on r0, r1, ra_min, Ra
  have hr0_le : ((r0 : ℝ) / S) ≤ Real.exp (toReal s0) := by
    have h1 := expPtLo_sound s0; have hge := expPtLo_ge_B s0
    rwa [show expPtLo s0 = B + r0 by dsimp [r0]; omega, toReal_B_add] at h1
  have hr1_ge : Real.exp (toReal s1) ≤ ((r1 : ℝ) / S) := by
    have h1 := expPtHi_sound s1; have hge := expPtHi_ge_B s1
    rwa [show expPtHi s1 = B + r1 by dsimp [r1]; omega, toReal_B_add] at h1
  have has_hi_ge : α * toReal s1 ≤ toReal as_hi := by
    dsimp only [as_hi]
    by_cases h1 : B ≤ s1
    · simp only [ble_of_le h1, ↓reduceIte]; rw [toReal_B_add]
      have hs1_eq : toReal s1 = ((s1 - B : Nat) : ℝ) / S := by
        conv_lhs => rw [show s1 = B + (s1 - B) by omega]
        rw [toReal_B_add]
      rw [hs1_eq]
      exact le_trans (mul_le_mul_of_nonneg_right ha1_ge (nat_div_S_nonneg _)) (le_pMulHi a1 (s1 - B))
    · simp only [ble_of_not_le h1, Bool.false_eq_true, ↓reduceIte]
      have hs1_eq : toReal s1 = -(((B - s1 : Nat) : ℝ) / S) := by
        conv_lhs => rw [show s1 = B - (B - s1) by omega]
        rw [toReal_B_sub (by omega)]
      rw [hs1_eq]
      have hmul : ((a0 : ℝ) / S) * (((B - s1 : Nat) : ℝ) / S) ≤ α * (((B - s1 : Nat) : ℝ) / S) :=
        mul_le_mul_of_nonneg_right ha0_le (nat_div_S_nonneg _)
      have hpl := pMulLo_le a0 (B - s1)
      have hge := toReal_B_sub_ge (pMulLo a0 (B - s1))
      linarith
  have has_lo_le : toReal as_lo ≤ α * toReal s0 := by
    dsimp only [as_lo]
    by_cases h1 : B ≤ s0
    · simp only [ble_of_le h1, ↓reduceIte]; rw [toReal_B_add]
      have hs0_eq : toReal s0 = ((s0 - B : Nat) : ℝ) / S := by
        conv_lhs => rw [show s0 = B + (s0 - B) by omega]
        rw [toReal_B_add]
      rw [hs0_eq]
      exact le_trans (pMulLo_le a0 (s0 - B)) (mul_le_mul_of_nonneg_right ha0_le (nat_div_S_nonneg _))
    · simp only [ble_of_not_le h1, Bool.false_eq_true, ↓reduceIte]
      have ha1_b : a1 ≤ 2 * S := by dsimp [a1]; omega
      have hs0_b' : B - s0 ≤ 10 * S := by omega
      have hpm_leB : pMulHi a1 (B - s0) ≤ B :=
        le_trans (pMulHi_mono ha1_b hs0_b') (by decide +kernel)
      rw [toReal_B_sub hpm_leB]
      have hs0_eq : toReal s0 = -(((B - s0 : Nat) : ℝ) / S) := by
        conv_lhs => rw [show s0 = B - (B - s0) by omega]
        rw [toReal_B_sub (by omega)]
      rw [hs0_eq]
      have hmul : α * (((B - s0 : Nat) : ℝ) / S) ≤ ((a1 : ℝ) / S) * (((B - s0 : Nat) : ℝ) / S) :=
        mul_le_mul_of_nonneg_right ha1_ge (nat_div_S_nonneg _)
      have hph := le_pMulHi a1 (B - s0)
      linarith
  have hRa_ge : Real.exp (α * toReal s1) ≤ ((Ra : ℝ) / S) := by
    have h1 := expPtHi_sound as_hi; have hge := expPtHi_ge_B as_hi
    rw [show expPtHi as_hi = B + Ra by dsimp [Ra]; omega, toReal_B_add] at h1
    exact le_trans (Real.exp_le_exp.mpr has_hi_ge) h1
  have hramin_le : ((ra_min : ℝ) / S) ≤ Real.exp (α * toReal s0) := by
    have h1 := expPtLo_sound as_lo; have hge := expPtLo_ge_B as_lo
    rw [show expPtLo as_lo = B + ra_min by dsimp [ra_min]; omega, toReal_B_add] at h1
    exact le_trans h1 (Real.exp_le_exp.mpr has_lo_le)
  -- Uniform bound |(K6'' t α s).re| ≤ F2 / S on [toReal s0, toReal s1]
  have hF2_bound : ∀ s ∈ Icc (toReal s0) (toReal s1), |(K6'' t α s).re| ≤ ((F2 : ℝ) / S) := by
    intro s hs_mem
    refine le_trans (Complex.abs_re_le_norm _) ?_
    dsimp only [K6'']
    set L : ℂ := (s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ)
    set W : ℂ := Complex.exp ((α : ℂ) * L)
    set Z : ℂ := Complex.I * (t : ℂ) * Complex.exp L
    rw [norm_mul]
    have hL_le : ‖L‖ ≤ ((Lb : ℝ) / S) := by
      have h1 := norm_add_le (s : ℂ) (Complex.I * ((Real.pi / 6 : ℝ) : ℂ))
      rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos Real.pi_pos (by norm_num))] at h1
      have habs_s : |s| ≤ ((s_abs : ℝ) / S) := by
        have hmax : |s| ≤ max |toReal s0| |toReal s1| := by
          rw [abs_le]
          constructor
          · have := neg_abs_le (toReal s0); linarith [hs_mem.1, le_max_left |toReal s0| |toReal s1|]
          · have := le_abs_self (toReal s1); linarith [hs_mem.2, le_max_right |toReal s0| |toReal s1|]
        rw [oAbs_sound s0, oAbs_sound s1] at hmax
        have heq : max (((oAbs s0 : Nat) : ℝ) / S) (((oAbs s1 : Nat) : ℝ) / S) = ((s_abs : ℝ) / S) := by
          dsimp only [s_abs]; rw [oMax_eq_max]
          by_cases hm : oAbs s0 ≤ oAbs s1
          · rw [max_eq_right hm, max_eq_right ((div_le_div_iff_of_pos_right hS).mpr (by exact_mod_cast hm))]
          · have hlt := le_of_not_ge hm
            rw [max_eq_left hlt, max_eq_left ((div_le_div_iff_of_pos_right hS).mpr (by exact_mod_cast hlt))]
        rwa [heq] at hmax
      have hLb_eq : ((Lb : ℝ) / S) = ((s_abs : ℝ) / S) + ((TH_HI : ℝ) / S) := by dsimp [Lb]; push_cast; ring
      linarith [h1, th_bounds.2]
    have hr0_s : 0 < Real.exp s := Real.exp_pos s
    have hW_eq : ‖W‖ = Real.exp (α * s) := by
      dsimp only [W, L]
      have hlog := Real.log_exp s
      have h1 : ‖Complex.exp ((α : ℂ) * ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ)))‖ = (Real.exp s) ^ α := by
        simpa [hlog] using norm_cexp_mul_L (α := α) (θ := Real.pi / 6) hr0_s
      rw [h1, Real.rpow_def_of_pos hr0_s, Real.log_exp, mul_comm]
    have hW_le : ‖W‖ ≤ ((Ra : ℝ) / S) := by
      rw [hW_eq]
      exact le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs_mem.2 hα_pos.le)) hRa_ge
    have hZ_le : ‖Z‖ ≤ ((Tb : ℝ) / S) := by
      dsimp only [Z, L]
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht_nn,
        Complex.exp_add, norm_mul, Complex.norm_exp_ofReal,
        show ‖Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ))‖ = 1 by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _,
        mul_one]
      have hexp : Real.exp s ≤ ((r1 : ℝ) / S) := le_trans (Real.exp_le_exp.mpr hs_mem.2) hr1_ge
      exact le_trans (mul_le_mul ht1_ge hexp (Real.exp_pos s).le (nat_div_S_nonneg t1)) (le_pMulHi t1 r1)
    have hαn : ‖(α : ℂ)‖ = α := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα_pos]
    have haRa_ge : α * ‖W‖ ≤ ((aRa : ℝ) / S) :=
      le_trans (mul_le_mul ha1_ge hW_le (norm_nonneg _) (nat_div_S_nonneg a1)) (le_pMulHi a1 Ra)
    have ha2Ra_ge : α * (α * ‖W‖) ≤ ((a2Ra : ℝ) / S) :=
      le_trans (mul_le_mul ha1_ge haRa_ge (mul_nonneg hα_pos.le (norm_nonneg _)) (nat_div_S_nonneg a1)) (le_pMulHi a1 aRa)
    have haLb_ge : α * ‖L‖ ≤ ((aLb : ℝ) / S) :=
      le_trans (mul_le_mul ha1_ge hL_le (norm_nonneg _) (nat_div_S_nonneg a1)) (le_pMulHi a1 Lb)
    have hQ_le : ‖1 + (α : ℂ) * W * L‖ ≤ ((Q : ℝ) / S) := by
      have h1 := norm_add_le (1 : ℂ) ((α : ℂ) * W * L)
      rw [norm_one, norm_mul, norm_mul, hαn] at h1
      have hm := le_trans (mul_le_mul haRa_ge hL_le (norm_nonneg _) (nat_div_S_nonneg aRa)) (le_pMulHi aRa Lb)
      have hQ_eq : ((Q : ℝ) / S) = 1 + ((pMulHi aRa Lb : Nat) : ℝ) / S := by
        dsimp [Q]; rw [Nat.cast_add, add_div, div_self hS.ne']
      linarith
    have hDQ_le : ‖(α : ℂ) * W * ((α : ℂ) * L + 1)‖ ≤ ((DQ : ℝ) / S) := by
      rw [norm_mul, norm_mul, hαn]
      have hbr : ‖(α : ℂ) * L + 1‖ ≤ ((aLb + S : Nat) : ℝ) / S := by
        have h1 := norm_add_le ((α : ℂ) * L) (1 : ℂ)
        rw [norm_one, norm_mul, hαn] at h1
        have heq : ((aLb + S : Nat) : ℝ) / S = ((aLb : ℝ) / S) + 1 := by
          rw [Nat.cast_add, add_div, div_self hS.ne']
        linarith
      exact le_trans (mul_le_mul haRa_ge hbr (norm_nonneg _) (nat_div_S_nonneg aRa)) (le_pMulHi aRa (aLb + S))
    have hD2Q_le : ‖(α : ℂ) * (α : ℂ) * W * ((α : ℂ) * L + 2)‖ ≤ ((D2Q : ℝ) / S) := by
      rw [norm_mul, norm_mul, norm_mul, hαn,
        show α * α * ‖W‖ * ‖(α : ℂ) * L + 2‖ = (α * (α * ‖W‖)) * ‖(α : ℂ) * L + 2‖ by ring]
      have hbr : ‖(α : ℂ) * L + 2‖ ≤ ((aLb + 2 * S : Nat) : ℝ) / S := by
        have h1 := norm_add_le ((α : ℂ) * L) (2 : ℂ)
        rw [show ‖(2 : ℂ)‖ = 2 by norm_num, norm_mul, hαn] at h1
        have heq : ((aLb + 2 * S : Nat) : ℝ) / S = ((aLb : ℝ) / S) + 2 := by
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_div, mul_div_cancel_right₀ _ hS.ne']
        linarith
      exact le_trans (mul_le_mul ha2Ra_ge hbr (norm_nonneg _) (nat_div_S_nonneg a2Ra)) (le_pMulHi a2Ra (aLb + 2 * S))
    have hM_le : ‖1 - (α : ℂ) * W + Z‖ ≤ ((M : ℝ) / S) := by
      have h1 := norm_add_le (1 - (α : ℂ) * W) Z
      have h2 := norm_sub_le (1 : ℂ) ((α : ℂ) * W)
      rw [norm_one, norm_mul, hαn] at h2
      have hM_eq : ((M : ℝ) / S) = 1 + ((aRa : ℝ) / S) + ((Tb : ℝ) / S) := by
        dsimp [M]; rw [Nat.cast_add, Nat.cast_add, add_div, add_div, div_self hS.ne']
      linarith
    have hDM_le : ‖-((α : ℂ) * (α : ℂ) * W) + Z‖ ≤ ((DM : ℝ) / S) := by
      have h1 := norm_add_le (-((α : ℂ) * (α : ℂ) * W)) Z
      rw [norm_neg, norm_mul, norm_mul, hαn] at h1
      have hmul : α * α * ‖W‖ = α * (α * ‖W‖) := by ring
      have hDM_eq : ((DM : ℝ) / S) = ((a2Ra : ℝ) / S) + ((Tb : ℝ) / S) := by dsimp [DM]; push_cast; ring
      linarith only [h1, hmul, ha2Ra_ge, hZ_le, hDM_eq]
    have hP2_le : ‖(α : ℂ) * (α : ℂ) * W * ((α : ℂ) * L + 2) +
        2 * ((α : ℂ) * W * ((α : ℂ) * L + 1)) * (1 - (α : ℂ) * W + Z) +
        (1 + (α : ℂ) * W * L) * (-((α : ℂ) * (α : ℂ) * W) + Z +
          (1 - (α : ℂ) * W + Z) * (1 - (α : ℂ) * W + Z))‖ ≤ ((P2 : ℝ) / S) := by
      have htri1 := norm_add_le
        ((α : ℂ) * (α : ℂ) * W * ((α : ℂ) * L + 2) + 2 * ((α : ℂ) * W * ((α : ℂ) * L + 1)) * (1 - (α : ℂ) * W + Z))
        ((1 + (α : ℂ) * W * L) * (-((α : ℂ) * (α : ℂ) * W) + Z + (1 - (α : ℂ) * W + Z) * (1 - (α : ℂ) * W + Z)))
      have htri2 := norm_add_le ((α : ℂ) * (α : ℂ) * W * ((α : ℂ) * L + 2))
        (2 * ((α : ℂ) * W * ((α : ℂ) * L + 1)) * (1 - (α : ℂ) * W + Z))
      have hmid : ‖2 * ((α : ℂ) * W * ((α : ℂ) * L + 1)) * (1 - (α : ℂ) * W + Z)‖ ≤ 2 * ((pMulHi DQ M : Nat) : ℝ) / S := by
        rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, mul_assoc]
        have hm := le_trans (mul_le_mul hDQ_le hM_le (norm_nonneg _) (nat_div_S_nonneg DQ)) (le_pMulHi DQ M)
        rw [mul_div_assoc]; linarith
      have hlast : ‖(1 + (α : ℂ) * W * L) * (-((α : ℂ) * (α : ℂ) * W) + Z +
          (1 - (α : ℂ) * W + Z) * (1 - (α : ℂ) * W + Z))‖ ≤ ((pMulHi Q (DM + pMulHi M M) : Nat) : ℝ) / S := by
        rw [norm_mul]
        have hbr : ‖-((α : ℂ) * (α : ℂ) * W) + Z + (1 - (α : ℂ) * W + Z) * (1 - (α : ℂ) * W + Z)‖ ≤
            ((DM + pMulHi M M : Nat) : ℝ) / S := by
          have ht := norm_add_le (-((α : ℂ) * (α : ℂ) * W) + Z) ((1 - (α : ℂ) * W + Z) * (1 - (α : ℂ) * W + Z))
          rw [norm_mul] at ht
          have hmm := le_trans (mul_le_mul hM_le hM_le (norm_nonneg _) (nat_div_S_nonneg M)) (le_pMulHi M M)
          have heq : ((DM + pMulHi M M : Nat) : ℝ) / S = ((DM : ℝ) / S) + ((pMulHi M M : Nat) : ℝ) / S := by push_cast; ring
          linarith
        exact le_trans (mul_le_mul hQ_le hbr (norm_nonneg _) (nat_div_S_nonneg Q)) (le_pMulHi Q (DM + pMulHi M M))
      have hP2_eq : ((P2 : ℝ) / S) = ((D2Q : ℝ) / S) + 2 * ((pMulHi DQ M : Nat) : ℝ) / S +
          ((pMulHi Q (DM + pMulHi M M) : Nat) : ℝ) / S := by dsimp [P2]; push_cast; ring
      linarith
    have hE_le : ‖Complex.exp (-W + Z + L)‖ ≤ ((E_max : ℝ) / S) := by
      rw [Complex.norm_exp, Complex.add_re, Complex.add_re, Complex.neg_re]
      have hL_re : L.re = s := by dsimp [L]; simp
      have hlog := Real.log_exp s
      have hW_re : W.re = Real.exp (α * s) * Real.cos (α * (Real.pi / 6)) := by
        dsimp only [W, L]
        have h1 : (Complex.exp ((α : ℂ) * ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ)))).re =
            (Real.exp s) ^ α * Real.cos (α * (Real.pi / 6)) := by
          simpa [hlog] using re_cexp_mul_L (α := α) (θ := Real.pi / 6) hr0_s
        rw [h1, Real.rpow_def_of_pos hr0_s, Real.log_exp, mul_comm s α]
      have hZ_re : Z.re = -(t * Real.exp s / 2) := by
        dsimp only [Z, L]
        have h1 : (Complex.I * (t : ℂ) * Complex.exp ((s : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ))).re =
            -(t * Real.exp s * Real.sin (Real.pi / 6)) := by
          simpa [hlog] using re_I_mul_t_mul_cexp_L (t := t) (θ := Real.pi / 6) hr0_s
        rw [h1, Real.sin_pi_div_six]; ring
      rw [hL_re, hW_re, hZ_re]
      have hu_ge : ((u_min : ℝ) / S) ≤ Real.exp (α * s) * Real.cos (α * (Real.pi / 6)) := by
        have h1 : ((ra_min : ℝ) / S) ≤ Real.exp (α * s) :=
          le_trans hramin_le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs_mem.1 hα_pos.le))
        exact le_trans (pMulLo_le ra_min cp_lo_u) (mul_le_mul h1 hcp (nat_div_S_nonneg cp_lo_u) (Real.exp_pos _).le)
      have htr_ge : ((tr_min : ℝ) / S) ≤ t * Real.exp s / 2 := by
        have h1 : ((r0 : ℝ) / S) ≤ Real.exp s := le_trans hr0_le (Real.exp_le_exp.mpr hs_mem.1)
        have h2 : ((pMulLo t0 r0 : Nat) : ℝ) / S ≤ t * Real.exp s :=
          le_trans (pMulLo_le t0 r0) (mul_le_mul ht0_le h1 (nat_div_S_nonneg r0) ht_nn)
        have h3 : ((tr_min : ℝ) / S) ≤ (((pMulLo t0 r0 : Nat) : ℝ) / S) / 2 := by
          dsimp only [tr_min]
          have hd := nat_div_le_real (pMulLo t0 r0) 2 (by decide)
          rw [div_le_iff₀ hS]
          calc (((pMulLo t0 r0 / 2 : Nat) : ℝ)) ≤ ((pMulLo t0 r0 : Nat) : ℝ) / 2 := hd
            _ = (((pMulLo t0 r0 : Nat) : ℝ) / S) / 2 * S := by rw [div_right_comm, div_mul_cancel₀ _ hS.ne']
        linarith
      have harg_le : -(Real.exp (α * s) * Real.cos (α * (Real.pi / 6))) + -(t * Real.exp s / 2) + s ≤
          toReal (s1 - u_min - tr_min) := by
        have h1 : toReal s1 - ((u_min : ℝ) / S) ≤ toReal (s1 - u_min) := toReal_sub_nat_ge s1 u_min
        have h2 : toReal (s1 - u_min) - ((tr_min : ℝ) / S) ≤ toReal (s1 - u_min - tr_min) :=
          toReal_sub_nat_ge (s1 - u_min) tr_min
        linarith [hs_mem.2]
      have hE_hi := expPtHi_sound (s1 - u_min - tr_min)
      have hE_ge := expPtHi_ge_B (s1 - u_min - tr_min)
      rw [show expPtHi (s1 - u_min - tr_min) = B + E_max by dsimp [E_max]; omega, toReal_B_add] at hE_hi
      exact le_trans (Real.exp_le_exp.mpr harg_le) hE_hi
    exact le_trans (mul_le_mul hP2_le hE_le (norm_nonneg _) (nat_div_S_nonneg P2)) (le_pMulHi P2 E_max)
  -- Apply midpoint_error_le!
  have hmid := midpoint_error_le (f := k6 t α) (f' := fun s => (K6' t α s).re) (f'' := fun s => (K6'' t α s).re)
    (toReal_mono hs_le) (nat_div_S_nonneg F2)
    (fun s _ => Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_K6_and_K6' t α s).1)
    (fun s _ => Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_K6_and_K6' t α s).2)
    ((by unfold K6''; fun_prop : Continuous fun s => (K6'' t α s).re).continuousOn)
    hF2_bound
  have hh_eq : toReal s1 - toReal s0 = ((h : ℝ) / S) := by
    dsimp only [toReal, h]; rw [Nat.cast_sub hs_le]; ring
  have hh3_ge : (toReal s1 - toReal s0) ^ 3 ≤ ((h3 : ℝ) / S) := by
    rw [hh_eq]
    have h1 : ((h : ℝ) / S) * ((h : ℝ) / S) ≤ ((h2 : ℝ) / S) := le_pMulHi h h
    have h2' : ((h2 : ℝ) / S) * ((h : ℝ) / S) ≤ ((h3 : ℝ) / S) := le_pMulHi h2 h
    have hp : ((h : ℝ) / S) ^ 3 = ((h : ℝ) / S) * ((h : ℝ) / S) * ((h : ℝ) / S) := by ring
    rw [hp]
    exact le_trans (mul_le_mul_of_nonneg_right h1 (nat_div_S_nonneg h)) h2'
  have hfinal : (toReal s1 - toReal s0) ^ 3 / 24 * ((F2 : ℝ) / S) ≤
      (((h3 * F2 + 24 * S - 1) / (24 * S) : Nat) : ℝ) / S := by
    have h1 : (toReal s1 - toReal s0) ^ 3 / 24 * ((F2 : ℝ) / S) ≤ (((h3 * F2 : Nat) : ℝ) / ((24 * S : Nat) : ℝ)) / S := by
      have hm := mul_le_mul_of_nonneg_right hh3_ge (nat_div_S_nonneg F2)
      have heq : ((h3 : ℝ) / S) * ((F2 : ℝ) / S) / 24 = (((h3 * F2 : Nat) : ℝ) / ((24 * S : Nat) : ℝ)) / S := by
        push_cast; ring
      linarith
    have h2' : ((h3 * F2 : Nat) : ℝ) / ((24 * S : Nat) : ℝ) ≤ (((h3 * F2 + 24 * S - 1) / (24 * S) : Nat) : ℝ) :=
      real_div_le_ceil (h3 * F2) (24 * S) (by decide +kernel)
    exact le_trans h1 ((div_le_div_iff_of_pos_right hS).mpr h2')
  exact le_trans hmid hfinal

lemma tailErrHi_sound {t α : ℝ} {t0_o A_s B_s : Nat}
    (ht0_B : B ≤ t0_o) (ht : toReal t0_o ≤ t) (hα : α ∈ Ioo (1 : ℝ) 2)
    (hA_le : A_s ≤ B) (hB_ge : B ≤ B_s) :
    |∫ s in Iic (toReal A_s), k6 t α s| + |∫ s in Ioi (toReal B_s), k6 t α s| ≤
      ((tailErrHi t0_o A_s B_s : Nat) : ℝ) / (S : ℝ) := by
  have hS := S_pos
  have ht0_nn : 0 ≤ toReal t0_o := by
    rw [show t0_o = B + (t0_o - B) by omega, toReal_B_add]; exact nat_div_S_nonneg _
  have ht_nn : 0 ≤ t := le_trans ht0_nn ht
  have hA_np : toReal A_s ≤ 0 := by
    rw [show A_s = B - (B - A_s) by omega, toReal_B_sub (by omega)]
    have : (0 : ℝ) ≤ ((B - A_s : Nat) : ℝ) / S := nat_div_S_nonneg _
    linarith
  have hB_nn : 0 ≤ toReal B_s := by
    rw [show B_s = B + (B_s - B) by omega, toReal_B_add]; exact nat_div_S_nonneg _
  dsimp only [tailErrHi]
  set t0 := t0_o - B
  set eA := expPtHi A_s - B
  set e2A := expPtHi (2 * A_s - B) - B
  set negA := B - A_s
  set left := eA + pMulHi (negA + 3 * S / 2) e2A
  set rate := 7 * S / 16 + t0 / 2
  set R := expPtLo B_s - B
  set rateR := pMulLo rate R
  set eR := expPtHi (B - rateR) - B
  set right := (2049 * S * eR + rate - 1) / rate
  -- Left tail
  have hleft : |∫ s in Iic (toReal A_s), k6 t α s| ≤ ((left : ℝ) / S) := by
    have hlb := left_tail_k6_bound ht_nn hα hA_np
    have heA : Real.exp (toReal A_s) ≤ ((eA : ℝ) / S) := by
      have h1 := expPtHi_sound A_s; have hge := expPtHi_ge_B A_s
      rwa [show expPtHi A_s = B + eA by dsimp [eA]; omega, toReal_B_add] at h1
    have he2A : Real.exp (2 * toReal A_s) ≤ ((e2A : ℝ) / S) := by
      have h2_ge : 2 * toReal A_s ≤ toReal (2 * A_s - B) := by
        dsimp only [toReal]
        by_cases h : B ≤ 2 * A_s
        · rw [Nat.cast_sub h]; push_cast; exact le_of_eq (by ring)
        · have h0 : 2 * A_s - B = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge h)
          rw [h0]; simp only [Nat.cast_zero, zero_sub]
          have hR : (2 * A_s : ℝ) ≤ (B : ℝ) := by exact_mod_cast le_of_not_ge h
          rw [show 2 * (((A_s : ℝ) - (B : ℝ)) / S) = (2 * (A_s : ℝ) - 2 * (B : ℝ)) / S by ring]
          exact (div_le_div_iff_of_pos_right hS).mpr (by linarith)
      have h1 := expPtHi_sound (2 * A_s - B); have hge := expPtHi_ge_B (2 * A_s - B)
      rw [show expPtHi (2 * A_s - B) = B + e2A by dsimp [e2A]; omega, toReal_B_add] at h1
      exact le_trans (Real.exp_le_exp.mpr h2_ge) h1
    have hnegA : -toReal A_s + 3 / 2 = ((negA + 3 * S / 2 : Nat) : ℝ) / S := by
      rw [show A_s = B - negA by dsimp [negA]; omega, toReal_B_sub (by dsimp [negA]; omega)]
      have h3S : ((3 * S / 2 : Nat) : ℝ) / S = 3 / 2 := by norm_num [S]
      rw [Nat.cast_add, add_div, h3S]; ring
    have hprod : (-toReal A_s + 3 / 2) * Real.exp (2 * toReal A_s) ≤ ((pMulHi (negA + 3 * S / 2) e2A : Nat) : ℝ) / S := by
      rw [hnegA]
      exact le_trans (mul_le_mul_of_nonneg_left he2A (nat_div_S_nonneg _)) (le_pMulHi _ _)
    have hl_eq : ((left : ℝ) / S) = ((eA : ℝ) / S) + ((pMulHi (negA + 3 * S / 2) e2A : Nat) : ℝ) / S := by
      dsimp [left]; push_cast; ring
    linarith
  -- Right tail
  have hright : |∫ s in Ioi (toReal B_s), k6 t α s| ≤ ((right : ℝ) / S) := by
    have hrb := right_tail_k6_bound ht0_nn ht hα hB_nn
    have hrate_pos : 0 < rate := by
      have h7pos : 0 < 7 * S / 16 := by decide +kernel
      dsimp only [rate]; omega
    have hrate_le : ((rate : ℝ) / S) ≤ 7 / 16 + toReal t0_o / 2 := by
      rw [show t0_o = B + t0 by dsimp [t0]; omega, toReal_B_add]
      have h7 : ((7 * S / 16 : Nat) : ℝ) / S = 7 / 16 := by norm_num [S]
      have hd : ((t0 / 2 : Nat) : ℝ) ≤ (t0 : ℝ) / 2 := nat_div_le_real t0 2 (by decide)
      have h2 : ((t0 / 2 : Nat) : ℝ) / S ≤ ((t0 : ℝ) / S) / 2 := by
        rw [div_le_iff₀ hS]
        calc ((t0 / 2 : Nat) : ℝ) ≤ (t0 : ℝ) / 2 := hd
          _ = ((t0 : ℝ) / S) / 2 * S := by rw [div_right_comm, div_mul_cancel₀ _ hS.ne']
      have heq : ((rate : ℝ) / S) = ((7 * S / 16 : Nat) : ℝ) / S + ((t0 / 2 : Nat) : ℝ) / S := by
        dsimp [rate]; push_cast; ring
      linarith
    have hR_le : ((R : ℝ) / S) ≤ Real.exp (toReal B_s) := by
      have h1 := expPtLo_sound B_s; have hge := expPtLo_ge_B B_s
      rwa [show expPtLo B_s = B + R by dsimp [R]; omega, toReal_B_add] at h1
    have hrateR_le : ((rateR : ℝ) / S) ≤ (7 / 16 + toReal t0_o / 2) * Real.exp (toReal B_s) :=
      le_trans (pMulLo_le rate R) (mul_le_mul hrate_le hR_le (nat_div_S_nonneg R) (by linarith))
    have heR_ge : Real.exp (-((7 / 16 + toReal t0_o / 2) * Real.exp (toReal B_s))) ≤ ((eR : ℝ) / S) := by
      have h1 := expPtHi_sound (B - rateR); have hge := expPtHi_ge_B (B - rateR)
      rw [show expPtHi (B - rateR) = B + eR by dsimp [eR]; omega, toReal_B_add] at h1
      have hneg_le : -((7 / 16 + toReal t0_o / 2) * Real.exp (toReal B_s)) ≤ toReal (B - rateR) :=
        le_trans (by linarith) (toReal_B_sub_ge rateR)
      exact le_trans (Real.exp_le_exp.mpr hneg_le) h1
    have hrateR_pos : (0 : ℝ) < (rate : ℝ) / S := div_pos (by exact_mod_cast hrate_pos) hS
    have hdiv_le : 2049 / (7 / 16 + toReal t0_o / 2) ≤ 2049 / ((rate : ℝ) / S) :=
      div_le_div_of_nonneg_left (by norm_num) hrateR_pos hrate_le
    have hprod : 2049 / (7 / 16 + toReal t0_o / 2) * Real.exp (-((7 / 16 + toReal t0_o / 2) * Real.exp (toReal B_s))) ≤
        2049 / ((rate : ℝ) / S) * ((eR : ℝ) / S) :=
      mul_le_mul hdiv_le heR_ge (Real.exp_pos _).le (div_nonneg (by norm_num) hrateR_pos.le)
    have hceil : 2049 / ((rate : ℝ) / S) * ((eR : ℝ) / S) ≤ ((right : ℝ) / S) := by
      have hc := real_div_le_ceil (2049 * S * eR) rate hrate_pos
      have heq : 2049 / ((rate : ℝ) / S) * ((eR : ℝ) / S) = (((2049 * S * eR : Nat) : ℝ) / (rate : ℝ)) / S := by
        have hrate_ne : (rate : ℝ) ≠ 0 := by exact_mod_cast hrate_pos.ne'
        push_cast; field_simp [hS.ne', hrate_ne]
      rw [heq]; exact (div_le_div_iff_of_pos_right hS).mpr hc
    exact le_trans hrb (le_trans hprod hceil)
  have hsum : ((left + right : Nat) : ℝ) / S = ((left : ℝ) / S) + ((right : ℝ) / S) := by push_cast; ring
  linarith

/-! #### Analytical Tail Checker (`t ≥ 10`, 16 subintervals) -/

def checkTailEntry (w : Nat × Nat × Nat × Nat × Nat × Nat) : Bool :=
  let (a0, a1, l1_lo, l2_hi, nls1, la2) := w
  if !Nat.ble S a0 || !Nat.ble a0 a1 || !Nat.ble a1 (2 * S) then false
  else
    let th1_lo := (PI_LO * S) / (2 * a1)
    let th1_hi := (PI_HI * S + 2 * a1 - 1) / (2 * a1)
    let s1_iv := (iSinCosPos ⟨B + th1_lo, B + th1_hi⟩).1
    if !Nat.ble (B + 1) s1_iv.lo then false
    else
      let s1_lo := s1_iv.lo - B
      let th0_lo := (PI_LO * S) / (2 * a0)
      let th0_hi := (PI_HI * S + 2 * a0 - 1) / (2 * a0)
      let s0_iv := (iSinCosPos ⟨B + th0_lo, B + th0_hi⟩).1
      if !Nat.ble B s0_iv.hi then false
      else
        let s0_hi := s0_iv.hi - B
        let ph1_lo := pMulLo a1 PI2_LO
        let ph1_hi := pMulHi a1 PI2_HI
        let sin_a1_iv := (iSinCosPos ⟨B + ph1_lo, B + ph1_hi⟩).1
        let sin_a1_lo := if Nat.ble B sin_a1_iv.lo then sin_a1_iv.lo - B else 0
        let ph0_lo := pMulLo a0 PI2_LO
        let ph0_hi := pMulHi a0 PI2_HI
        let cos_a0_iv := (iSinCosPos ⟨B + ph0_lo, B + ph0_hi⟩).2
        let neg_cos_a0_lo := if Nat.ble cos_a0_iv.hi B then B - cos_a0_iv.hi else 0
        let ok1 := Nat.ble ((expPtHi (B + l1_lo) - B) * (a1 + S)) (10 * S * S)
        let ok2 := Nat.ble (10 * s0_hi * S) ((expPtLo (B + l2_hi) - B) * (2 * a0))
        let ok3 := Nat.ble nls1 B && Nat.ble (expPtHi (B - nls1) - B) s1_lo
        let ok4 := Nat.ble (a1 + 2 * S) (expPtLo (B + la2) - B)
        if !ok1 || !ok2 || !ok3 || !ok4 then false
        else
          let rhs_lo := pMulLo sin_a1_lo (pMulLo a0 l1_lo + S) + pMulLo neg_cos_a0_lo (pMulLo a0 PI2_LO)
          let exp_num := pMulHi (2 * a1 + S) nls1 + pMulHi (a1 - S) la2
          let exp_den := pMulLo a0 LN10_LO
          let pref_hi := expPtHi (B + exp_num - exp_den) - B
          let num3 := pMulHi (pMulHi (2 * a1 + S) (2 * a1 + 2 * S)) (2 * a1 + 3 * S)
          let s1_3 := pMulLo (pMulLo s1_lo s1_lo) s1_lo
          let e_lo := expPtLo (B + S) - B
          let den3 := 3 * pMulLo e_lo (1000 * s1_3)
          if den3 == 0 then false
          else
            let rem3_hi := (2 * num3 * S + den3 - 1) / den3
            let br_hi := S / 2 + pMulHi a1 (l2_hi + rem3_hi + th0_hi)
            let lhs_hi := pMulHi (pMulHi pref_hi (a1 + S)) br_hi
            Nat.ble lhs_hi rhs_lo

def tailCovers : Nat → List (Nat × Nat × Nat × Nat × Nat × Nat) → Bool
  | cur, [] => cur == 2 * S
  | cur, w :: rest =>
    w.1 == cur && checkTailEntry w && tailCovers w.2.1 rest

def checkTail16 (wits : List (Nat × Nat × Nat × Nat × Nat × Nat)) : Bool :=
  tailCovers S wits

lemma checkTailEntry_sound {w : Nat × Nat × Nat × Nat × Nat × Nat}
    (hok : checkTailEntry w = true) {t α : ℝ} (ht : 10 ≤ t) (hα : α ∈ Ioo (1 : ℝ) 2)
    (hα0 : ((w.1 : ℝ) / S) ≤ α) (hα1 : α ≤ ((w.2.1 : ℝ) / S)) :
    0 ≤ H t α := by
  rcases w with ⟨a0, a1, l1_lo, l2_hi, nls1, la2⟩
  dsimp only [checkTailEntry] at hok
  dsimp only at hα0 hα1
  have hS := S_pos
  -- Extract initial domain checks
  split at hok
  · exact absurd hok (by decide)
  rename_i hdom
  have ha0_ge : S ≤ a0 := by
    by_contra hc; simp [ble_of_not_le hc] at hdom
  have ha01 : a0 ≤ a1 := by
    by_contra hc; simp [ble_of_not_le hc] at hdom
  have ha1_le : a1 ≤ 2 * S := by
    by_contra hc; simp [ble_of_not_le hc] at hdom
  set a0R : ℝ := (a0 : ℝ) / S
  set a1R : ℝ := (a1 : ℝ) / S
  have ha0R : 1 ≤ a0R := by
    dsimp only [a0R]; rw [le_div_iff₀ hS, one_mul]; exact_mod_cast ha0_ge
  have ha1R : a1R ≤ 2 := by
    dsimp only [a1R]; rw [div_le_iff₀ hS]; have : (a1 : ℝ) ≤ (2 * S : Nat) := by exact_mod_cast ha1_le
    push_cast at this; linarith
  have ha0_pos : 0 < a0 := lt_of_lt_of_le S_nat_pos ha0_ge
  have ha1_pos : 0 < a1 := lt_of_lt_of_le ha0_pos ha01
  have ha0R_pos : 0 < a0R := nat_div_S_pos ha0_pos
  have ha1R_pos : 0 < a1R := nat_div_S_pos ha1_pos
  have ha0R_nn : 0 ≤ a0R := ha0R_pos.le
  have ha1R_nn : 0 ≤ a1R := ha1R_pos.le
  -- Extract s1_iv check
  set th1_lo := (PI_LO * S) / (2 * a1)
  set th1_hi := (PI_HI * S + 2 * a1 - 1) / (2 * a1)
  set s1_iv := (iSinCosPos ⟨B + th1_lo, B + th1_hi⟩).1
  split at hok
  · exact absurd hok (by decide)
  rename_i hs1_chk
  have hs1_gt : B + 1 ≤ s1_iv.lo := by
    by_contra hc; simp [ble_of_not_le hc] at hs1_chk
  set s1_lo := s1_iv.lo - B
  have hs1_lo_pos : 0 < s1_lo := by dsimp [s1_lo]; omega
  -- Extract s0_iv check
  set th0_lo := (PI_LO * S) / (2 * a0)
  set th0_hi := (PI_HI * S + 2 * a0 - 1) / (2 * a0)
  set s0_iv := (iSinCosPos ⟨B + th0_lo, B + th0_hi⟩).1
  split at hok
  · exact absurd hok (by decide)
  rename_i hs0_chk
  have hs0_geB : B ≤ s0_iv.hi := by
    by_contra hc; simp [ble_of_not_le hc] at hs0_chk
  set s0_hi := s0_iv.hi - B
  -- Trig enclosures
  have hth1_in : InIv (Real.pi / (2 * a1R)) ⟨B + th1_lo, B + th1_hi⟩ := by
    constructor
    · dsimp only; rw [toReal_B_add]
      have hd := nat_div_le_real (PI_LO * S) (2 * a1) (by omega)
      have hpi := pi_bounds.1
      have h1 : ((th1_lo : ℝ) / S) ≤ ((PI_LO : ℝ) / S) / (2 * a1R) := by
        dsimp only [a1R]; rw [div_le_iff₀ hS]
        have ha1_ne : (a1 : ℝ) ≠ 0 := by exact_mod_cast ha1_pos.ne'
        calc (th1_lo : ℝ) ≤ ((PI_LO * S : Nat) : ℝ) / ((2 * a1 : Nat) : ℝ) := hd
          _ = ((PI_LO : ℝ) / S) / (2 * ((a1 : ℝ) / S)) * S := by
              push_cast; field_simp [hS.ne', ha1_ne]
      exact le_trans h1 (div_le_div_of_nonneg_right hpi (mul_nonneg (by norm_num) ha1R_nn))
    · dsimp only; rw [toReal_B_add]
      have hc := real_div_le_ceil (PI_HI * S) (2 * a1) (by omega)
      have hpi := pi_bounds.2
      have h1 : ((PI_HI : ℝ) / S) / (2 * a1R) ≤ ((th1_hi : ℝ) / S) := by
        dsimp only [a1R]; rw [le_div_iff₀ hS]
        have ha1_ne : (a1 : ℝ) ≠ 0 := by exact_mod_cast ha1_pos.ne'
        calc ((PI_HI : ℝ) / S) / (2 * ((a1 : ℝ) / S)) * S = ((PI_HI * S : Nat) : ℝ) / ((2 * a1 : Nat) : ℝ) := by
              push_cast; field_simp [hS.ne', ha1_ne]
          _ ≤ (th1_hi : ℝ) := hc
      exact le_trans (div_le_div_of_nonneg_right hpi (mul_nonneg (by norm_num) ha1R_nn)) h1
  have hs1_in := (iSinCosPos_sound hth1_in (Nat.le_add_right B _)).1
  have hs1_le : ((s1_lo : ℝ) / S) ≤ Real.sin (Real.pi / (2 * a1R)) := by
    have h1 := hs1_in.2.2.1; rwa [show s1_iv.lo = B + s1_lo by dsimp [s1_lo]; omega, toReal_B_add] at h1
  have hth0_in : InIv (Real.pi / (2 * a0R)) ⟨B + th0_lo, B + th0_hi⟩ := by
    constructor
    · dsimp only; rw [toReal_B_add]
      have hd := nat_div_le_real (PI_LO * S) (2 * a0) (by omega)
      have hpi := pi_bounds.1
      have h1 : ((th0_lo : ℝ) / S) ≤ ((PI_LO : ℝ) / S) / (2 * a0R) := by
        dsimp only [a0R]; rw [div_le_iff₀ hS]
        have ha0_ne : (a0 : ℝ) ≠ 0 := by exact_mod_cast ha0_pos.ne'
        calc (th0_lo : ℝ) ≤ ((PI_LO * S : Nat) : ℝ) / ((2 * a0 : Nat) : ℝ) := hd
          _ = ((PI_LO : ℝ) / S) / (2 * ((a0 : ℝ) / S)) * S := by
              push_cast; field_simp [hS.ne', ha0_ne]
      exact le_trans h1 (div_le_div_of_nonneg_right hpi (mul_nonneg (by norm_num) ha0R_nn))
    · dsimp only; rw [toReal_B_add]
      have hc := real_div_le_ceil (PI_HI * S) (2 * a0) (by omega)
      have hpi := pi_bounds.2
      have h1 : ((PI_HI : ℝ) / S) / (2 * a0R) ≤ ((th0_hi : ℝ) / S) := by
        dsimp only [a0R]; rw [le_div_iff₀ hS]
        have ha0_ne : (a0 : ℝ) ≠ 0 := by exact_mod_cast ha0_pos.ne'
        calc ((PI_HI : ℝ) / S) / (2 * ((a0 : ℝ) / S)) * S = ((PI_HI * S : Nat) : ℝ) / ((2 * a0 : Nat) : ℝ) := by
              push_cast; field_simp [hS.ne', ha0_ne]
          _ ≤ (th0_hi : ℝ) := hc
      exact le_trans (div_le_div_of_nonneg_right hpi (mul_nonneg (by norm_num) ha0R_nn)) h1
  have hth0_hi_ge : Real.pi / (2 * a0R) ≤ ((th0_hi : ℝ) / S) := by
    have h1 := hth0_in.2; dsimp only at h1; rwa [toReal_B_add] at h1
  have hs0_in := (iSinCosPos_sound hth0_in (Nat.le_add_right B _)).1
  have hs0_ge : Real.sin (Real.pi / (2 * a0R)) ≤ ((s0_hi : ℝ) / S) := by
    have h1 := hs0_in.2.2.2; rwa [show s0_iv.hi = B + s0_hi by dsimp [s0_hi]; omega, toReal_B_add] at h1
  -- sin(a1 * π / 2) and -cos(a0 * π / 2)
  set ph1_lo := pMulLo a1 PI2_LO; set ph1_hi := pMulHi a1 PI2_HI
  set sin_a1_iv := (iSinCosPos ⟨B + ph1_lo, B + ph1_hi⟩).1
  set sin_a1_lo := if Nat.ble B sin_a1_iv.lo then sin_a1_iv.lo - B else 0
  have hph1_in : InIv (a1R * (Real.pi / 2)) ⟨B + ph1_lo, B + ph1_hi⟩ := by
    constructor
    · dsimp only; rw [toReal_B_add]
      exact le_trans (pMulLo_le a1 PI2_LO) (mul_le_mul_of_nonneg_left pi2_bounds.1 ha1R_nn)
    · dsimp only; rw [toReal_B_add]
      exact le_trans (mul_le_mul_of_nonneg_left pi2_bounds.2 ha1R_nn) (le_pMulHi a1 PI2_HI)
  have hsin_a1_in := (iSinCosPos_sound hph1_in (Nat.le_add_right B _)).1
  have hsin_a1_nn : 0 ≤ Real.sin (a1R * Real.pi / 2) :=
    Real.sin_nonneg_of_mem_Icc ⟨by nlinarith only [ha1R_nn, Real.pi_pos], by nlinarith only [ha1R, Real.pi_pos]⟩
  have hsin_a1_le : ((sin_a1_lo : ℝ) / S) ≤ Real.sin (a1R * Real.pi / 2) := by
    dsimp only [sin_a1_lo]
    by_cases h1 : B ≤ sin_a1_iv.lo
    · simp only [ble_of_le h1, ↓reduceIte]
      have h2 := hsin_a1_in.2.2.1
      rw [show sin_a1_iv.lo = B + (sin_a1_iv.lo - B) by omega, toReal_B_add, show a1R * (Real.pi / 2) = a1R * Real.pi / 2 by ring] at h2
      exact h2
    · simp only [ble_of_not_le h1, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_div]; exact hsin_a1_nn
  set ph0_lo := pMulLo a0 PI2_LO; set ph0_hi := pMulHi a0 PI2_HI
  set cos_a0_iv := (iSinCosPos ⟨B + ph0_lo, B + ph0_hi⟩).2
  set neg_cos_a0_lo := if Nat.ble cos_a0_iv.hi B then B - cos_a0_iv.hi else 0
  have hph0_in : InIv (a0R * (Real.pi / 2)) ⟨B + ph0_lo, B + ph0_hi⟩ := by
    constructor
    · dsimp only; rw [toReal_B_add]
      exact le_trans (pMulLo_le a0 PI2_LO) (mul_le_mul_of_nonneg_left pi2_bounds.1 ha0R_nn)
    · dsimp only; rw [toReal_B_add]
      exact le_trans (mul_le_mul_of_nonneg_left pi2_bounds.2 ha0R_nn) (le_pMulHi a0 PI2_HI)
  have hcos_a0_in := (iSinCosPos_sound hph0_in (Nat.le_add_right B _)).2
  have hneg_cos_a0_nn : 0 ≤ -Real.cos (a0R * Real.pi / 2) := by
    have ha01R : a0R ≤ a1R := (div_le_div_iff_of_pos_right hS).mpr (by exact_mod_cast ha01)
    have hle0 : Real.cos (a0R * Real.pi / 2) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith only [ha0R, Real.pi_pos]) (by nlinarith only [ha1R, ha01R, Real.pi_pos])
    linarith only [hle0]
  have hneg_cos_a0_le : ((neg_cos_a0_lo : ℝ) / S) ≤ -Real.cos (a0R * Real.pi / 2) := by
    dsimp only [neg_cos_a0_lo]
    by_cases h1 : cos_a0_iv.hi ≤ B
    · simp only [ble_of_le h1, ↓reduceIte]
      have h2 := hcos_a0_in.2.2.2
      rw [show cos_a0_iv.hi = B - (B - cos_a0_iv.hi) by omega, toReal_B_sub (by omega),
        show a0R * (Real.pi / 2) = a0R * Real.pi / 2 by ring] at h2
      linarith only [h2]
    · simp only [ble_of_not_le h1, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_div]; exact hneg_cos_a0_nn
  -- Extract the 4 log witness checks
  set ok1 := Nat.ble ((expPtHi (B + l1_lo) - B) * (a1 + S)) (10 * S * S)
  set ok2 := Nat.ble (10 * s0_hi * S) ((expPtLo (B + l2_hi) - B) * (2 * a0))
  set ok3 := Nat.ble nls1 B && Nat.ble (expPtHi (B - nls1) - B) s1_lo
  set ok4 := Nat.ble (a1 + 2 * S) (expPtLo (B + la2) - B)
  split at hok
  · exact absurd hok (by decide)
  rename_i hoks
  have hok1_t : ok1 = true := by
    by_contra h; simp only [Bool.not_eq_true] at h
    simp only [h, Bool.not_false, Bool.true_or, not_true_eq_false] at hoks
  have hok2_t : ok2 = true := by
    by_contra h; simp only [Bool.not_eq_true] at h
    simp only [h, Bool.not_false, Bool.true_or, Bool.or_true, not_true_eq_false] at hoks
  have hok3_t : ok3 = true := by
    by_contra h; simp only [Bool.not_eq_true] at h
    simp only [h, Bool.not_false, Bool.true_or, Bool.or_true, not_true_eq_false] at hoks
  have hok4_t : ok4 = true := by
    by_contra h; simp only [Bool.not_eq_true] at h
    simp only [h, Bool.not_false, Bool.or_true, not_true_eq_false] at hoks
  have hok1 : (expPtHi (B + l1_lo) - B) * (a1 + S) ≤ 10 * S * S := Nat.ble_eq.mp hok1_t
  have hok2 : 10 * s0_hi * S ≤ (expPtLo (B + l2_hi) - B) * (2 * a0) := Nat.ble_eq.mp hok2_t
  have hok3a : nls1 ≤ B := Nat.ble_eq.mp (Bool.and_eq_true_iff.mp hok3_t).1
  have hok3b : expPtHi (B - nls1) - B ≤ s1_lo := Nat.ble_eq.mp (Bool.and_eq_true_iff.mp hok3_t).2
  have hok4 : a1 + 2 * S ≤ expPtLo (B + la2) - B := Nat.ble_eq.mp hok4_t
  -- Convert the 4 witness checks into real log inequalities
  have hl1 : ((l1_lo : ℝ) / S) ≤ Real.log (10 / (a1R + 1)) := by
    have he := expPtHi_sound (B + l1_lo); have hge := expPtHi_ge_B (B + l1_lo)
    rw [toReal_B_add, show expPtHi (B + l1_lo) = B + (expPtHi (B + l1_lo) - B) by omega, toReal_B_add] at he
    have hR : ((expPtHi (B + l1_lo) - B : Nat) : ℝ) * ((a1 + S : Nat) : ℝ) ≤ (10 * S * S : Nat) := by exact_mod_cast hok1
    have hfrac : ((expPtHi (B + l1_lo) - B : Nat) : ℝ) / S ≤ 10 / (a1R + 1) := by
      have ha11 : (0 : ℝ) < a1R + 1 := add_pos ha1R_pos zero_lt_one
      rw [div_le_div_iff₀ hS ha11]
      have ha11_eq : a1R + 1 = ((a1 + S : Nat) : ℝ) / S := by
        dsimp only [a1R]; rw [Nat.cast_add, add_div, div_self hS.ne']
      rw [ha11_eq]
      have hmul : ((expPtHi (B + l1_lo) - B : Nat) : ℝ) * ((a1 + S : Nat) : ℝ) / S ≤ ((10 * S * S : Nat) : ℝ) / S :=
        (div_le_div_iff_of_pos_right hS).mpr hR
      calc ((expPtHi (B + l1_lo) - B : Nat) : ℝ) * (((a1 + S : Nat) : ℝ) / S)
          = ((expPtHi (B + l1_lo) - B : Nat) : ℝ) * ((a1 + S : Nat) : ℝ) / S := by ring
        _ ≤ ((10 * S * S : Nat) : ℝ) / S := hmul
        _ = 10 * (S : ℝ) := by
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ hS.ne']
    have hlog := Real.log_le_log (Real.exp_pos _) (le_trans he hfrac)
    rwa [Real.log_exp] at hlog
  have hl2 : Real.log (10 * Real.sin (Real.pi / (2 * a0R)) / (2 * a0R)) ≤ ((l2_hi : ℝ) / S) := by
    have he := expPtLo_sound (B + l2_hi); have hge := expPtLo_ge_B (B + l2_hi)
    rw [toReal_B_add, show expPtLo (B + l2_hi) = B + (expPtLo (B + l2_hi) - B) by omega, toReal_B_add] at he
    have hR : ((10 * s0_hi * S : Nat) : ℝ) ≤ ((expPtLo (B + l2_hi) - B : Nat) : ℝ) * ((2 * a0 : Nat) : ℝ) := by exact_mod_cast hok2
    have h2a0_pos : (0 : ℝ) < 2 * a0R := mul_pos two_pos ha0R_pos
    have hs0_pos : 0 < Real.sin (Real.pi / (2 * a0R)) :=
      Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos h2a0_pos)
        (by rw [div_lt_iff₀ h2a0_pos]; nlinarith only [ha0R, Real.pi_pos])
    have harg_le : 10 * Real.sin (Real.pi / (2 * a0R)) / (2 * a0R) ≤ Real.exp ((l2_hi : ℝ) / S) := by
      have h1 : 10 * Real.sin (Real.pi / (2 * a0R)) / (2 * a0R) ≤ 10 * ((s0_hi : ℝ) / S) / (2 * a0R) :=
        div_le_div_of_nonneg_right (by linarith only [hs0_ge]) h2a0_pos.le
      have h2 : 10 * ((s0_hi : ℝ) / S) / (2 * a0R) ≤ ((expPtLo (B + l2_hi) - B : Nat) : ℝ) / S := by
        rw [div_le_div_iff₀ h2a0_pos hS]
        have hlhs : 10 * ((s0_hi : ℝ) / S) * S = ((10 * s0_hi * S : Nat) : ℝ) / S := by
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ hS.ne',
            mul_assoc, div_mul_cancel₀ _ hS.ne']
        have hrhs : ((expPtLo (B + l2_hi) - B : Nat) : ℝ) * (2 * a0R) =
            ((expPtLo (B + l2_hi) - B : Nat) : ℝ) * ((2 * a0 : Nat) : ℝ) / S := by
          dsimp only [a0R]; push_cast; ring
        rw [hlhs, hrhs]
        exact (div_le_div_iff_of_pos_right hS).mpr hR
      exact le_trans h1 (le_trans h2 he)
    have hlog := Real.log_le_log (div_pos (mul_pos (by norm_num) hs0_pos) h2a0_pos) harg_le
    rwa [Real.log_exp] at hlog
  have hnls1 : -Real.log (Real.sin (Real.pi / (2 * a1R))) ≤ ((nls1 : ℝ) / S) := by
    have he := expPtHi_sound (B - nls1); have hge := expPtHi_ge_B (B - nls1)
    rw [toReal_B_sub hok3a, show expPtHi (B - nls1) = B + (expPtHi (B - nls1) - B) by omega, toReal_B_add] at he
    have h1 : ((expPtHi (B - nls1) - B : Nat) : ℝ) / S ≤ ((s1_lo : ℝ) / S) :=
      (div_le_div_iff_of_pos_right hS).mpr (by exact_mod_cast hok3b)
    have hlog := Real.log_le_log (Real.exp_pos _) (le_trans he (le_trans h1 hs1_le))
    rw [Real.log_exp] at hlog; linarith only [hlog]
  have hla2 : Real.log (a1R + 2) ≤ ((la2 : ℝ) / S) := by
    have he := expPtLo_sound (B + la2); have hge := expPtLo_ge_B (B + la2)
    rw [toReal_B_add, show expPtLo (B + la2) = B + (expPtLo (B + la2) - B) by omega, toReal_B_add] at he
    have h1 : a1R + 2 ≤ ((expPtLo (B + la2) - B : Nat) : ℝ) / S := by
      have ha12 : a1R + 2 = ((a1 + 2 * S : Nat) : ℝ) / S := by
        dsimp only [a1R]; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_div, mul_div_cancel_right₀ _ hS.ne']
      rw [ha12]; exact (div_le_div_iff_of_pos_right hS).mpr (by exact_mod_cast hok4)
    have hlog := Real.log_le_log (add_pos ha1R_pos two_pos) (le_trans h1 he)
    rwa [Real.log_exp] at hlog
  -- Extract final check
  set rhs_lo := pMulLo sin_a1_lo (pMulLo a0 l1_lo + S) + pMulLo neg_cos_a0_lo (pMulLo a0 PI2_LO)
  set exp_num := pMulHi (2 * a1 + S) nls1 + pMulHi (a1 - S) la2
  set exp_den := pMulLo a0 LN10_LO
  set pref_hi := expPtHi (B + exp_num - exp_den) - B
  set num3 := pMulHi (pMulHi (2 * a1 + S) (2 * a1 + 2 * S)) (2 * a1 + 3 * S)
  set s1_3 := pMulLo (pMulLo s1_lo s1_lo) s1_lo
  set e_lo := expPtLo (B + S) - B
  set den3 := 3 * pMulLo e_lo (1000 * s1_3)
  split at hok
  · exact absurd hok (by decide)
  rename_i hden_ne
  have hden_pos : 0 < den3 := Nat.pos_of_ne_zero (by simpa using hden_ne)
  set rem3_hi := (2 * num3 * S + den3 - 1) / den3
  set br_hi := S / 2 + pMulHi a1 (l2_hi + rem3_hi + th0_hi)
  set lhs_hi := pMulHi (pMulHi pref_hi (a1 + S)) br_hi
  have hmain_nat : lhs_hi ≤ rhs_lo := Nat.ble_eq.mp hok
  -- Bound RHS from below by rhs_lo / S
  have hrhs_ge : ((rhs_lo : ℝ) / S) ≤
      Real.sin (a1R * Real.pi / 2) * (a0R * Real.log (10 / (a1R + 1)) + 1) +
        (-Real.cos (a0R * Real.pi / 2)) * (a0R * Real.pi / 2) := by
    have h1 : ((pMulLo a0 l1_lo + S : Nat) : ℝ) / S ≤ a0R * Real.log (10 / (a1R + 1)) + 1 := by
      have heq : ((pMulLo a0 l1_lo + S : Nat) : ℝ) / S = ((pMulLo a0 l1_lo : Nat) : ℝ) / S + 1 := by
        rw [Nat.cast_add, add_div, div_self hS.ne']
      rw [heq]
      have hm := le_trans (pMulLo_le a0 l1_lo) (mul_le_mul_of_nonneg_left hl1 ha0R_nn)
      linarith only [hm]
    have h2 : ((pMulLo sin_a1_lo (pMulLo a0 l1_lo + S) : Nat) : ℝ) / S ≤
        Real.sin (a1R * Real.pi / 2) * (a0R * Real.log (10 / (a1R + 1)) + 1) :=
      le_trans (pMulLo_le _ _) (mul_le_mul hsin_a1_le h1 (nat_div_S_nonneg _) hsin_a1_nn)
    have h3 : ((pMulLo a0 PI2_LO : Nat) : ℝ) / S ≤ a0R * Real.pi / 2 := by
      have hm := le_trans (pMulLo_le a0 PI2_LO) (mul_le_mul_of_nonneg_left pi2_bounds.1 ha0R_nn)
      have hr : a0R * (Real.pi / 2) = a0R * Real.pi / 2 := by ring
      linarith only [hm, hr]
    have h4 : ((pMulLo neg_cos_a0_lo (pMulLo a0 PI2_LO) : Nat) : ℝ) / S ≤
        (-Real.cos (a0R * Real.pi / 2)) * (a0R * Real.pi / 2) :=
      le_trans (pMulLo_le _ _) (mul_le_mul hneg_cos_a0_le h3 (nat_div_S_nonneg _) hneg_cos_a0_nn)
    have hr_eq : ((rhs_lo : ℝ) / S) =
        ((pMulLo sin_a1_lo (pMulLo a0 l1_lo + S) : Nat) : ℝ) / S +
        ((pMulLo neg_cos_a0_lo (pMulLo a0 PI2_LO) : Nat) : ℝ) / S := by dsimp [rhs_lo]; push_cast; ring
    linarith only [h2, h4, hr_eq]
  -- Bound LHS from above by lhs_hi / S
  have hs1_pos : 0 < Real.sin (Real.pi / (2 * a1R)) := lt_of_lt_of_le (nat_div_S_pos hs1_lo_pos) hs1_le
  have hpref_le : (10 : ℝ) ^ (-a0R) * (Real.sin (Real.pi / (2 * a1R))) ^ (-(2 * a1R + 1)) * (a1R + 2) ^ (a1R - 1) ≤
      ((pref_hi : ℝ) / S) := by
    have hrewrite : (10 : ℝ) ^ (-a0R) * (Real.sin (Real.pi / (2 * a1R))) ^ (-(2 * a1R + 1)) * (a1R + 2) ^ (a1R - 1) =
        Real.exp (-a0R * Real.log 10 + (2 * a1R + 1) * (-Real.log (Real.sin (Real.pi / (2 * a1R)))) +
          (a1R - 1) * Real.log (a1R + 2)) := by
      rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hs1_pos,
        Real.rpow_def_of_pos (add_pos ha1R_pos two_pos), ← Real.exp_add, ← Real.exp_add]
      exact congrArg Real.exp (by ring)
    rw [hrewrite]
    have h1 : (2 * a1R + 1) * (-Real.log (Real.sin (Real.pi / (2 * a1R)))) ≤ ((pMulHi (2 * a1 + S) nls1 : Nat) : ℝ) / S := by
      have heq : 2 * a1R + 1 = ((2 * a1 + S : Nat) : ℝ) / S := by
        dsimp only [a1R]; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_div, div_self hS.ne', mul_div_assoc]
      rw [heq]
      exact le_trans (mul_le_mul_of_nonneg_left hnls1 (nat_div_S_nonneg _)) (le_pMulHi _ _)
    have h2 : (a1R - 1) * Real.log (a1R + 2) ≤ ((pMulHi (a1 - S) la2 : Nat) : ℝ) / S := by
      have hgeS : S ≤ a1 := le_trans ha0_ge ha01
      have heq : a1R - 1 = ((a1 - S : Nat) : ℝ) / S := by
        dsimp only [a1R]; rw [Nat.cast_sub hgeS, sub_div, div_self hS.ne']
      rw [heq]
      exact le_trans (mul_le_mul_of_nonneg_left hla2 (nat_div_S_nonneg _)) (le_pMulHi _ _)
    have h3 : ((exp_den : ℝ) / S) ≤ a0R * Real.log 10 :=
      le_trans (pMulLo_le a0 LN10_LO) (mul_le_mul_of_nonneg_left ln10_lo_le ha0R_nn)
    have harg : -a0R * Real.log 10 + (2 * a1R + 1) * (-Real.log (Real.sin (Real.pi / (2 * a1R)))) +
        (a1R - 1) * Real.log (a1R + 2) ≤ toReal (B + exp_num - exp_den) := by
      have hge := toReal_sub_nat_ge (B + exp_num) exp_den
      rw [toReal_B_add] at hge
      have heq : ((exp_num : ℝ) / S) = ((pMulHi (2 * a1 + S) nls1 : Nat) : ℝ) / S + ((pMulHi (a1 - S) la2 : Nat) : ℝ) / S := by
        dsimp [exp_num]; push_cast; ring
      linarith only [h1, h2, h3, hge, heq]
    have he := expPtHi_sound (B + exp_num - exp_den); have hge := expPtHi_ge_B (B + exp_num - exp_den)
    rw [show expPtHi (B + exp_num - exp_den) = B + pref_hi by dsimp [pref_hi]; omega, toReal_B_add] at he
    exact le_trans (Real.exp_le_exp.mpr harg) he
  have hrem3_le : (2 / 3) * (2 * a1R + 1) * (2 * a1R + 2) * (2 * a1R + 3) /
      (Real.exp 1 * (10 * Real.sin (Real.pi / (2 * a1R))) ^ 3) ≤ ((rem3_hi : ℝ) / S) := by
    have hnum_le : (2 * a1R + 1) * (2 * a1R + 2) * (2 * a1R + 3) ≤ ((num3 : ℝ) / S) := by
      have h1 : 2 * a1R + 1 = ((2 * a1 + S : Nat) : ℝ) / S := by
        dsimp only [a1R]; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_div, div_self hS.ne', mul_div_assoc]
      have h2 : 2 * a1R + 2 = ((2 * a1 + 2 * S : Nat) : ℝ) / S := by
        dsimp only [a1R]; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, add_div, mul_div_cancel_right₀ _ hS.ne', mul_div_assoc]
      have h3 : 2 * a1R + 3 = ((2 * a1 + 3 * S : Nat) : ℝ) / S := by
        dsimp only [a1R]; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat, add_div, mul_div_cancel_right₀ _ hS.ne', mul_div_assoc]
      rw [h1, h2, h3]
      exact le_trans (mul_le_mul_of_nonneg_right (le_pMulHi _ _) (nat_div_S_nonneg _)) (le_pMulHi _ _)
    have hs13_le : ((s1_3 : ℝ) / S) ≤ (Real.sin (Real.pi / (2 * a1R))) ^ 3 := by
      have h1 := le_trans (pMulLo_le s1_lo s1_lo) (mul_le_mul hs1_le hs1_le (nat_div_S_nonneg _) hs1_pos.le)
      have h2 := le_trans (pMulLo_le (pMulLo s1_lo s1_lo) s1_lo) (mul_le_mul h1 hs1_le (nat_div_S_nonneg _) (mul_nonneg hs1_pos.le hs1_pos.le))
      have hpow : Real.sin (Real.pi / (2 * a1R)) * Real.sin (Real.pi / (2 * a1R)) * Real.sin (Real.pi / (2 * a1R)) =
          (Real.sin (Real.pi / (2 * a1R))) ^ 3 := by ring
      linarith only [h2, hpow]
    have hden_le : ((den3 : ℝ) / S) ≤ 3 * (Real.exp 1 * (10 * Real.sin (Real.pi / (2 * a1R))) ^ 3) := by
      have h1000 : ((1000 * s1_3 : Nat) : ℝ) / S ≤ (10 * Real.sin (Real.pi / (2 * a1R))) ^ 3 := by
        have hpow : (10 * Real.sin (Real.pi / (2 * a1R))) ^ 3 = 1000 * (Real.sin (Real.pi / (2 * a1R))) ^ 3 := by ring
        rw [hpow, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]; linarith only [hs13_le]
      have hm := le_trans (pMulLo_le e_lo (1000 * s1_3))
        (mul_le_mul exp_one_ge_E_LO h1000 (nat_div_S_nonneg _) (Real.exp_pos 1).le)
      have heq : ((den3 : ℝ) / S) = 3 * (((pMulLo e_lo (1000 * s1_3) : Nat) : ℝ) / S) := by
        dsimp [den3]; push_cast; ring
      linarith only [hm, heq]
    have hdenR_pos : (0 : ℝ) < (den3 : ℝ) / S := div_pos (by exact_mod_cast hden_pos) hS
    have hquot : (2 / 3) * (2 * a1R + 1) * (2 * a1R + 2) * (2 * a1R + 3) /
        (Real.exp 1 * (10 * Real.sin (Real.pi / (2 * a1R))) ^ 3) ≤
        (2 * ((num3 : ℝ) / S)) / ((den3 : ℝ) / S) := by
      have hrew : (2 / 3) * (2 * a1R + 1) * (2 * a1R + 2) * (2 * a1R + 3) /
          (Real.exp 1 * (10 * Real.sin (Real.pi / (2 * a1R))) ^ 3) =
          (2 * ((2 * a1R + 1) * (2 * a1R + 2) * (2 * a1R + 3))) /
          (3 * (Real.exp 1 * (10 * Real.sin (Real.pi / (2 * a1R))) ^ 3)) := by ring
      rw [hrew]
      exact div_le_div₀ (mul_nonneg (by norm_num) (nat_div_S_nonneg num3)) (by linarith only [hnum_le]) hdenR_pos hden_le
    have hceil := real_div_le_ceil (2 * num3 * S) den3 hden_pos
    have heq : (2 * ((num3 : ℝ) / S)) / ((den3 : ℝ) / S) = (((2 * num3 * S : Nat) : ℝ) / (den3 : ℝ)) / S := by
      have hden_ne' : (den3 : ℝ) ≠ 0 := by exact_mod_cast hden_pos.ne'
      push_cast; field_simp [hS.ne', hden_ne']
    exact le_trans hquot (by rw [heq]; exact (div_le_div_iff_of_pos_right hS).mpr hceil)
  have hbr_le : 1 / 2 + a1R * (Real.log (10 * Real.sin (Real.pi / (2 * a0R)) / (2 * a0R)) +
      (2 / 3) * (2 * a1R + 1) * (2 * a1R + 2) * (2 * a1R + 3) /
        (Real.exp 1 * (10 * Real.sin (Real.pi / (2 * a1R))) ^ 3) +
      Real.pi / (2 * a0R)) ≤ ((br_hi : ℝ) / S) := by
    have hsum : Real.log (10 * Real.sin (Real.pi / (2 * a0R)) / (2 * a0R)) +
        (2 / 3) * (2 * a1R + 1) * (2 * a1R + 2) * (2 * a1R + 3) /
          (Real.exp 1 * (10 * Real.sin (Real.pi / (2 * a1R))) ^ 3) +
        Real.pi / (2 * a0R) ≤ ((l2_hi + rem3_hi + th0_hi : Nat) : ℝ) / S := by
      have hsp : ((l2_hi + rem3_hi + th0_hi : Nat) : ℝ) / S =
          ((l2_hi : ℝ) / S) + ((rem3_hi : ℝ) / S) + ((th0_hi : ℝ) / S) := by push_cast; ring
      linarith only [hl2, hrem3_le, hth0_hi_ge, hsp]
    have hm := le_trans (mul_le_mul_of_nonneg_left hsum ha1R_nn)
      (le_pMulHi a1 (l2_hi + rem3_hi + th0_hi))
    have hhalf : ((S / 2 : Nat) : ℝ) / S = 1 / 2 := by norm_num [S]
    have hbr_eq : ((br_hi : ℝ) / S) = ((S / 2 : Nat) : ℝ) / S + ((pMulHi a1 (l2_hi + rem3_hi + th0_hi) : Nat) : ℝ) / S := by
      dsimp [br_hi]; push_cast; ring
    linarith only [hm, hhalf, hbr_eq]
  have hlhs_le : (10 : ℝ) ^ (-a0R) * (Real.sin (Real.pi / (2 * a1R))) ^ (-(2 * a1R + 1)) *
      (a1R + 1) * (a1R + 2) ^ (a1R - 1) *
      (1 / 2 + a1R * (Real.log (10 * Real.sin (Real.pi / (2 * a0R)) / (2 * a0R)) +
        (2 / 3) * (2 * a1R + 1) * (2 * a1R + 2) * (2 * a1R + 3) /
          (Real.exp 1 * (10 * Real.sin (Real.pi / (2 * a1R))) ^ 3) +
        Real.pi / (2 * a0R))) ≤ ((lhs_hi : ℝ) / S) := by
    have hrew : (10 : ℝ) ^ (-a0R) * (Real.sin (Real.pi / (2 * a1R))) ^ (-(2 * a1R + 1)) *
        (a1R + 1) * (a1R + 2) ^ (a1R - 1) =
        ((10 : ℝ) ^ (-a0R) * (Real.sin (Real.pi / (2 * a1R))) ^ (-(2 * a1R + 1)) * (a1R + 2) ^ (a1R - 1)) * (a1R + 1) := by ring
    rw [hrew]
    have ha11 : a1R + 1 = ((a1 + S : Nat) : ℝ) / S := by
      dsimp only [a1R]; rw [Nat.cast_add, add_div, div_self hS.ne']
    have h1 : ((10 : ℝ) ^ (-a0R) * (Real.sin (Real.pi / (2 * a1R))) ^ (-(2 * a1R + 1)) * (a1R + 2) ^ (a1R - 1)) * (a1R + 1) ≤
        ((pMulHi pref_hi (a1 + S) : Nat) : ℝ) / S := by
      rw [ha11]
      exact le_trans (mul_le_mul_of_nonneg_right hpref_le (nat_div_S_nonneg _)) (le_pMulHi pref_hi (a1 + S))
    have hbr_nn : 0 ≤ 1 / 2 + a1R * (Real.log (10 * Real.sin (Real.pi / (2 * a0R)) / (2 * a0R)) +
        (2 / 3) * (2 * a1R + 1) * (2 * a1R + 2) * (2 * a1R + 3) /
          (Real.exp 1 * (10 * Real.sin (Real.pi / (2 * a1R))) ^ 3) + Real.pi / (2 * a0R)) := by
      have h2a0_pos : (0 : ℝ) < 2 * a0R := mul_pos two_pos ha0R_pos
      have ha0R_le2 : a0R ≤ 2 := le_trans ((div_le_div_iff_of_pos_right hS).mpr (by exact_mod_cast ha01)) ha1R
      have hs0_ge_half : (1 / 2 : ℝ) ≤ Real.sin (Real.pi / (2 * a0R)) := by
        rw [← Real.sin_pi_div_six]
        have hle_pi2 : Real.pi / (2 * a0R) ≤ Real.pi / 2 := by
          rw [div_le_div_iff₀ h2a0_pos two_pos]; nlinarith only [ha0R, Real.pi_pos]
        have hge_pi6 : Real.pi / 6 ≤ Real.pi / (2 * a0R) := by
          rw [div_le_div_iff₀ (by norm_num) h2a0_pos]
          nlinarith only [ha0R_le2, Real.pi_pos]
        exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩
          ⟨by linarith only [hge_pi6, Real.pi_pos], hle_pi2⟩ hge_pi6
      have harg_ge1 : 1 ≤ 10 * Real.sin (Real.pi / (2 * a0R)) / (2 * a0R) := by
        rw [le_div_iff₀ h2a0_pos]
        linarith only [hs0_ge_half, ha0R_le2]
      have hlog_nn : 0 ≤ Real.log (10 * Real.sin (Real.pi / (2 * a0R)) / (2 * a0R)) := Real.log_nonneg harg_ge1
      have hrem_nn : 0 ≤ (2 / 3 : ℝ) * (2 * a1R + 1) * (2 * a1R + 2) * (2 * a1R + 3) /
          (Real.exp 1 * (10 * Real.sin (Real.pi / (2 * a1R))) ^ 3) :=
        div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [ha1R_nn])) (by linarith only [ha1R_nn])) (by linarith only [ha1R_nn]))
          (mul_nonneg (Real.exp_pos 1).le (pow_nonneg (mul_nonneg (by norm_num) hs1_pos.le) 3))
      have hpi_nn : 0 ≤ Real.pi / (2 * a0R) := div_nonneg Real.pi_pos.le h2a0_pos.le
      have hmul_nn : 0 ≤ a1R * (Real.log (10 * Real.sin (Real.pi / (2 * a0R)) / (2 * a0R)) +
          (2 / 3) * (2 * a1R + 1) * (2 * a1R + 2) * (2 * a1R + 3) /
            (Real.exp 1 * (10 * Real.sin (Real.pi / (2 * a1R))) ^ 3) + Real.pi / (2 * a0R)) :=
        mul_nonneg ha1R_nn (by linarith only [hlog_nn, hrem_nn, hpi_nn])
      linarith only [hmul_nn]
    exact le_trans (mul_le_mul h1 hbr_le hbr_nn (nat_div_S_nonneg _)) (le_pMulHi _ _)
  have hmid_ineq : ((lhs_hi : ℝ) / S) ≤ ((rhs_lo : ℝ) / S) :=
    (div_le_div_iff_of_pos_right hS).mpr (by exact_mod_cast hmain_nat)
  exact H_nonneg_of_tail_subinterval ht hα ha0R ha1R hα0 hα1 (le_trans hlhs_le (le_trans hmid_ineq hrhs_ge))

lemma tailCovers_sound {cur : Nat} {wits : List (Nat × Nat × Nat × Nat × Nat × Nat)}
    (hok : tailCovers cur wits = true) {t α : ℝ} (ht : 10 ≤ t) (hα : α ∈ Ioo (1 : ℝ) 2)
    (hcur : ((cur : ℝ) / S) ≤ α) :
    0 ≤ H t α := by
  induction wits generalizing cur with
  | nil =>
    dsimp only [tailCovers] at hok
    have heq : cur = 2 * S := beq_iff_eq.mp hok
    subst heq
    have h2 : ((2 * S : Nat) : ℝ) / S = 2 := by push_cast; field_simp [S_pos.ne']
    linarith [hα.2]
  | cons w rest ih =>
    dsimp only [tailCovers] at hok
    have h1 := Bool.and_eq_true_iff.mp hok
    have h2 := Bool.and_eq_true_iff.mp h1.1
    have hcur_eq : w.1 = cur := beq_iff_eq.mp h2.1
    by_cases hle : α ≤ ((w.2.1 : ℝ) / S)
    · exact checkTailEntry_sound h2.2 ht hα (by rwa [hcur_eq]) hle
    · push Not at hle
      exact ih h1.2 hle.le

lemma checkTail16_sound {wits : List (Nat × Nat × Nat × Nat × Nat × Nat)}
    (hok : checkTail16 wits = true) {t α : ℝ} (ht : 10 ≤ t) (hα : α ∈ Ioo (1 : ℝ) 2) :
    0 ≤ H t α :=
  tailCovers_sound hok ht hα (by rw [div_self S_pos.ne']; exact hα.1.le)

/-! #### Compact Region Checker `checkRegion` and Full Soundness Theorem -/

def segsCover : Nat → Nat → List (Nat × Nat) → Bool
  | cur, tgt, [] => cur == tgt
  | cur, tgt, (s0, s1) :: rest =>
    s0 == cur && Nat.ble s0 s1 && ((s0 + s1) % 2 == 0) && segsCover s1 tgt rest

def leavesCover (cur tgt : Nat) (tList : List Iv) : List Nat → Bool
  | [] => cur == tgt
  | idx :: rest =>
    match tList[idx]? with
    | none => false
    | some t_iv => t_iv.lo == cur && Nat.ble t_iv.lo t_iv.hi && leavesCover t_iv.hi tgt tList rest

def rowsCoverA (cur tgt : Nat) (aList cList : List Iv) : List (Nat × Nat × List Nat) → Bool
  | [] => cur == tgt
  | (ai, ci, _) :: rest =>
    match aList[ai]?, cList[ci]? with
    | some a_iv, some c_iv =>
      a_iv.lo == cur && Nat.ble a_iv.lo a_iv.hi &&
        Nat.ble c_iv.lo a_iv.lo && Nat.ble a_iv.hi c_iv.hi &&
        rowsCoverA a_iv.hi tgt aList cList rest
    | _, _ => false

def bandsCover : Nat → Nat → List (Iv × List (Nat × Nat × List Nat)) → Bool
  | cur, tgt, [] => cur == tgt
  | cur, tgt, (tb, _) :: rest =>
    tb.lo == cur && Nat.ble (tb.lo + 1) tb.hi && bandsCover tb.hi tgt rest

def checkLeaves (segs : List (Nat × Nat)) (aTab : List (Iv × Iv))
    (bTabs : List (List (Iv × Iv))) (thr : Nat) : List Nat → Bool
  | [] => true
  | idx :: rest =>
    match bTabs[idx]? with
    | none => false
    | some bTab =>
      if Nat.ble thr (dotLoLoop aTab bTab segs B) then checkLeaves segs aTab bTabs thr rest
      else false

def checkRegion (A_s B_s tLo tHi aLo aHi : Nat)
    (segs : List (Nat × Nat))
    (tList aList cList : List Iv)
    (bands : List (Iv × List (Nat × Nat × List Nat))) : Bool :=
  if !Nat.ble (B - 10 * S) A_s || !Nat.ble A_s B || !Nat.ble B B_s || !Nat.ble B_s (B + 4 * S) ||
     !Nat.ble B tLo || !Nat.ble (tLo + 1) tHi || !Nat.ble tHi (B + 10 * S) ||
     !Nat.ble (B + S) aLo || !Nat.ble (aLo + 1) aHi || !Nat.ble aHi (B + 2 * S) then false
  else if !segsCover A_s B_s segs || !bandsCover tLo tHi bands then false
  else if !tList.all (fun t_iv => Nat.ble B t_iv.lo && Nat.ble t_iv.lo t_iv.hi && Nat.ble t_iv.hi (B + 10 * S)) then false
  else if !aList.all (fun a_iv => Nat.ble (B + S) a_iv.lo && Nat.ble a_iv.lo a_iv.hi && Nat.ble a_iv.hi (B + 2 * S)) then false
  else if !cList.all (fun c_iv => Nat.ble (B + S) c_iv.lo && Nat.ble c_iv.lo c_iv.hi && Nat.ble c_iv.hi (B + 2 * S)) then false
  else
    let rTab := segs.map fun (s0, s1) => let m := (s0 + s1) / 2; iExp ⟨m, m⟩
    let bTabs := tList.map fun t => rTab.map fun r => evalB t r
    let aSC := aList.map fun a_iv => iSinCosPos (iPosMul a_iv thIv)
    let cSC := cList.map fun c_iv => iSinCosPos (iPosMul c_iv thIv)
    if !aSC.all (fun (sp, cp) => Nat.ble B sp.lo && Nat.ble B cp.lo) then false
    else if !cSC.all (fun (_, cp) => Nat.ble B cp.lo) then false
    else
      let aTabs := (aList.zip aSC).map fun (a_iv, (sp, cp)) =>
        (segs.zip rTab).map fun ((s0, s1), r) => evalA a_iv sp cp ((s0 + s1) / 2) r
      let cInfo := (cList.zip cSC).map fun (c_iv, (_, cp)) => (c_iv, cp.lo - B)
      bands.all fun (tb, rows) =>
        if !rowsCoverA aLo aHi aList cList rows then false
        else
          let te := tailErrHi tb.lo A_s B_s
          let cErrs := cInfo.map fun (c_iv, cp_lo_u) => sumSegErr c_iv cp_lo_u tb segs 0
          rows.all fun (ai, ci, idxs) =>
            if !leavesCover tb.lo tb.hi tList idxs then false
            else
              match aTabs[ai]?, cErrs[ci]? with
              | some aTab, some me => checkLeaves segs aTab bTabs (B + te + me + 1) idxs
              | _, _ => false

/-- Helper: splitting `∫_{Ioc cur tgt} k6` along `segs` and summing midpoint errors. -/
private lemma segsCover_bounds {cur tgt : Nat} {segs : List (Nat × Nat)}
    (hc : segsCover cur tgt segs = true) :
    cur ≤ tgt ∧ ∀ p ∈ segs, cur ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ tgt ∧ (p.1 + p.2) % 2 = 0 := by
  induction segs generalizing cur with
  | nil =>
    dsimp only [segsCover] at hc
    have heq : cur = tgt := beq_iff_eq.mp hc
    exact ⟨heq.le, fun _ h => absurd h List.not_mem_nil⟩
  | cons p rest ih =>
    rcases p with ⟨s0, s1⟩
    dsimp only [segsCover] at hc
    have h1 := Bool.and_eq_true_iff.mp hc
    have h2 := Bool.and_eq_true_iff.mp h1.1
    have h3 := Bool.and_eq_true_iff.mp h2.1
    have hs0 : s0 = cur := beq_iff_eq.mp h3.1
    have hle : s0 ≤ s1 := Nat.ble_eq.mp h3.2
    have heven : (s0 + s1) % 2 = 0 := beq_iff_eq.mp h2.2
    have ⟨hrest_le, hrest_mem⟩ := ih h1.2
    refine ⟨by omega, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact ⟨by omega, hle, hrest_le, heven⟩
    · have ⟨a, b, c, d⟩ := hrest_mem q hq'
      exact ⟨by omega, b, c, d⟩

private lemma integral_Ioc_add_of_segsCover {t α : ℝ} (ht : 0 ≤ t) (hα : α ∈ Ioo (1 : ℝ) 2)
    {cur tgt : Nat} {segs : List (Nat × Nat)} (hc : segsCover cur tgt segs = true) :
    ∫ s in Ioc (toReal cur) (toReal tgt), k6 t α s =
      (segs.map fun (s0, s1) => ∫ s in Ioc (toReal s0) (toReal s1), k6 t α s).sum := by
  have hint : Integrable (k6 t α) := Complex.reCLM.integrable_comp (integrable_K6 ht hα)
  induction segs generalizing cur with
  | nil =>
    dsimp only [segsCover] at hc
    have heq : cur = tgt := beq_iff_eq.mp hc
    subst heq; simp
  | cons p rest ih =>
    rcases p with ⟨s0, s1⟩
    dsimp only [segsCover] at hc
    have h1 := Bool.and_eq_true_iff.mp hc
    have h2 := Bool.and_eq_true_iff.mp h1.1
    have h3 := Bool.and_eq_true_iff.mp h2.1
    have hs0 : s0 = cur := beq_iff_eq.mp h3.1
    have hle : s0 ≤ s1 := Nat.ble_eq.mp h3.2
    have hrest := (segsCover_bounds h1.2).1
    subst hs0
    have hu : Ioc (toReal s0) (toReal tgt) = Ioc (toReal s0) (toReal s1) ∪ Ioc (toReal s1) (toReal tgt) :=
      (Set.Ioc_union_Ioc_eq_Ioc (toReal_mono hle) (toReal_mono hrest)).symm
    have hdisj : Disjoint (Ioc (toReal s0) (toReal s1)) (Ioc (toReal s1) (toReal tgt)) :=
      Set.Ioc_disjoint_Ioc_of_le (le_refl _)
    rw [hu, setIntegral_union hdisj measurableSet_Ioc hint.integrableOn hint.integrableOn,
      ih h1.2, List.map_cons, List.sum_cons]

private lemma sumSegErr_add (a_iv : Iv) (cp_lo_u : Nat) (tb : Iv) :
    ∀ (segs : List (Nat × Nat)) (acc : Nat),
      sumSegErr a_iv cp_lo_u tb segs acc = acc + sumSegErr a_iv cp_lo_u tb segs 0
  | [], acc => (Nat.add_zero acc).symm
  | (s0, s1) :: rest, acc => by
    unfold sumSegErr
    rw [sumSegErr_add a_iv cp_lo_u tb rest (acc + segErrHi a_iv cp_lo_u tb s0 s1),
        sumSegErr_add a_iv cp_lo_u tb rest (0 + segErrHi a_iv cp_lo_u tb s0 s1),
        Nat.zero_add, Nat.add_assoc]

private lemma segs_midpoint_err_le {t α : ℝ} {c_iv tb : Iv} {cp_lo_u A_s B_s : Nat}
    (hA : B - 10 * S ≤ A_s) (hB : B_s ≤ B + 4 * S)
    (hc_in : InIv α c_iv) (hc_lo : B + S ≤ c_iv.lo) (hc_hi : c_iv.hi ≤ B + 2 * S)
    (hcp : ((cp_lo_u : ℝ) / S) ≤ Real.cos (α * (Real.pi / 6)))
    (htb_in : InIv t tb) (htb_lo : B ≤ tb.lo) :
    ∀ {segs : List (Nat × Nat)},
      (∀ p ∈ segs, A_s ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ B_s ∧ (p.1 + p.2) % 2 = 0) →
      |(segs.map fun (s0, s1) => ∫ s in Ioc (toReal s0) (toReal s1), k6 t α s).sum -
        (segs.map fun (s0, s1) => (toReal s1 - toReal s0) * k6 t α (toReal ((s0 + s1) / 2))).sum| ≤
        ((sumSegErr c_iv cp_lo_u tb segs 0 : Nat) : ℝ) / (S : ℝ)
  | [], _ => by unfold sumSegErr; simp
  | (s0, s1) :: rest, hmem => by
    have hp := hmem (s0, s1) List.mem_cons_self
    have hrest : ∀ q ∈ rest, A_s ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ B_s ∧ (q.1 + q.2) % 2 = 0 :=
      fun q hq => hmem q (List.mem_cons_of_mem _ hq)
    have hmid_eq : toReal ((s0 + s1) / 2) = (toReal s0 + toReal s1) / 2 := by
      dsimp only [toReal]
      have h2 : 2 * ((s0 + s1) / 2) = s0 + s1 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hp.2.2.2)
      have h2R : (2 : ℝ) * (((s0 + s1) / 2 : Nat) : ℝ) = (s0 : ℝ) + (s1 : ℝ) := by exact_mod_cast h2
      have hlhs : ((((s0 + s1) / 2 : Nat) : ℝ) - (B : ℝ)) / S =
          ((2 : ℝ) * (((s0 + s1) / 2 : Nat) : ℝ) - 2 * (B : ℝ)) / (2 * S) := by ring
      rw [hlhs, h2R]; ring
    have h1 := segErrHi_sound hp.2.1 (le_trans hA hp.1) (le_trans hp.2.2.1 hB) hc_in hc_lo hc_hi hcp htb_in htb_lo
    rw [← hmid_eq] at h1
    have h2 := segs_midpoint_err_le hA hB hc_in hc_lo hc_hi hcp htb_in htb_lo hrest
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    unfold sumSegErr
    rw [sumSegErr_add, Nat.zero_add]
    have hsplit : (∫ s in Ioc (toReal s0) (toReal s1), k6 t α s) +
        (rest.map fun (x0, x1) => ∫ s in Ioc (toReal x0) (toReal x1), k6 t α s).sum -
        ((toReal s1 - toReal s0) * k6 t α (toReal ((s0 + s1) / 2)) +
          (rest.map fun (x0, x1) => (toReal x1 - toReal x0) * k6 t α (toReal ((x0 + x1) / 2))).sum) =
        ((∫ s in Ioc (toReal s0) (toReal s1), k6 t α s) -
          (toReal s1 - toReal s0) * k6 t α (toReal ((s0 + s1) / 2))) +
        ((rest.map fun (x0, x1) => ∫ s in Ioc (toReal x0) (toReal x1), k6 t α s).sum -
          (rest.map fun (x0, x1) => (toReal x1 - toReal x0) * k6 t α (toReal ((x0 + x1) / 2))).sum) := by ring
    rw [hsplit]
    have htri := abs_add_le
      ((∫ s in Ioc (toReal s0) (toReal s1), k6 t α s) - (toReal s1 - toReal s0) * k6 t α (toReal ((s0 + s1) / 2)))
      ((rest.map fun (x0, x1) => ∫ s in Ioc (toReal x0) (toReal x1), k6 t α s).sum -
        (rest.map fun (x0, x1) => (toReal x1 - toReal x0) * k6 t α (toReal ((x0 + x1) / 2))).sum)
    have hadd : ((segErrHi c_iv cp_lo_u tb s0 s1 + sumSegErr c_iv cp_lo_u tb rest 0 : Nat) : ℝ) / S =
        ((segErrHi c_iv cp_lo_u tb s0 s1 : Nat) : ℝ) / S + ((sumSegErr c_iv cp_lo_u tb rest 0 : Nat) : ℝ) / S := by
      push_cast; ring
    linarith only [h1, h2, htri, hadd]

/-- Soundness of `dotLoLoop`: whenever `0 < dotLoLoop aTab bTab segs acc`,
    `(dotLoLoop ... - acc) / S ≤ ∑_i (toReal s1_i - toReal s0_i) * k6 t α (toReal m_i)`. -/
private lemma dotLoLoop_sound {t α : ℝ} {aTab bTab : List (Iv × Iv)} {segs : List (Nat × Nat)} {acc : Nat}
    (hlenA : aTab.length = segs.length) (hlenB : bTab.length = segs.length)
    (hres_pos : 0 < dotLoLoop aTab bTab segs acc)
    (hpts : ∀ (i : Nat) (ha : i < segs.length),
      let (s0, s1) := segs[i]
      let m := (s0 + s1) / 2
      s0 ≤ s1 ∧
      InIvB (A6c α (toReal m)).re (aTab[i]'(by omega)).1 (100000000 * S) ∧
      InIvB (A6c α (toReal m)).im (aTab[i]'(by omega)).2 (100000000 * S) ∧
      InIvB (B6c t (toReal m)).re (bTab[i]'(by omega)).1 (2 * S) ∧
      InIvB (B6c t (toReal m)).im (bTab[i]'(by omega)).2 (2 * S)) :
    (((dotLoLoop aTab bTab segs acc : Nat) : ℝ) - (acc : ℝ)) / (S : ℝ) ≤
      (segs.map fun (s0, s1) => (toReal s1 - toReal s0) * k6 t α (toReal ((s0 + s1) / 2))).sum := by
  induction segs generalizing aTab bTab acc with
  | nil =>
    cases aTab <;> cases bTab <;> simp [dotLoLoop] at hlenA hlenB ⊢
  | cons p rest ih =>
    cases aTab with
    | nil => simp at hlenA
    | cons ap aRest =>
      cases bTab with
      | nil => simp at hlenB
      | cons bp bRest =>
        rcases p with ⟨s0, s1⟩; rcases ap with ⟨a1, a2⟩; rcases bp with ⟨b1, b2⟩
        have h0 := hpts 0 (by simp)
        dsimp only [List.getElem_cons_zero] at h0
        rcases h0 with ⟨hs01, ha1, ha2, hb1, hb2⟩
        have hm1 := (iMul_sound ha1 hb1 (by decide +kernel) (by decide +kernel) (by decide +kernel)).mono
          (by decide +kernel : pMulHi (100000000 * S) (2 * S) ≤ 200000000 * S)
        have hm2 := (iMul_sound ha2 hb2 (by decide +kernel) (by decide +kernel) (by decide +kernel)).mono
          (by decide +kernel : pMulHi (100000000 * S) (2 * S) ≤ 200000000 * S)
        have hsub := iSub_sound hm1 hm2 (by decide +kernel)
        have hk6_ge : toReal (iSub (iMul a1 b1) (iMul a2 b2)).lo ≤ k6 t α (toReal ((s0 + s1) / 2)) := by
          rw [k6_eq_factorized]; exact hsub.2.2.1
        set h := s1 - s0
        set lo := (iSub (iMul a1 b1) (iMul a2 b2)).lo
        have hh_eq : toReal s1 - toReal s0 = ((h : ℝ) / S) := by
          dsimp only [toReal, h]; rw [Nat.cast_sub hs01]; ring
        have hS := S_pos
        have hrest_pts : ∀ (i : Nat) (hi : i < rest.length),
            let (x0, x1) := rest[i]
            let m := (x0 + x1) / 2
            x0 ≤ x1 ∧
            InIvB (A6c α (toReal m)).re (aRest[i]'(by simp at hlenA; omega)).1 (100000000 * S) ∧
            InIvB (A6c α (toReal m)).im (aRest[i]'(by simp at hlenA; omega)).2 (100000000 * S) ∧
            InIvB (B6c t (toReal m)).re (bRest[i]'(by simp at hlenB; omega)).1 (2 * S) ∧
            InIvB (B6c t (toReal m)).im (bRest[i]'(by simp at hlenB; omega)).2 (2 * S) := by
          intro i hi; exact hpts (i + 1) (by simp; omega)
        dsimp only [dotLoLoop] at hres_pos ⊢
        rw [List.map_cons, List.sum_cons]
        by_cases hlo_ge : B ≤ lo
        · have hlo_ge' : B ≤ (iSub (iMul a1 b1) (iMul a2 b2)).lo := hlo_ge
          simp only [ble_of_le hlo_ge', ↓reduceIte] at hres_pos ⊢
          have hih := ih (by simp at hlenA; exact hlenA) (by simp at hlenB; exact hlenB) hres_pos hrest_pts
          have hterm : ((pMulLo h (lo - B) : Nat) : ℝ) / S ≤ (toReal s1 - toReal s0) * k6 t α (toReal ((s0 + s1) / 2)) := by
            rw [hh_eq]
            have hlo_eq : toReal lo = ((lo - B : Nat) : ℝ) / S := by
              conv_lhs => rw [(Nat.add_sub_of_le hlo_ge).symm]
              rw [toReal_B_add]
            rw [hlo_eq] at hk6_ge
            exact le_trans (pMulLo_le h (lo - B)) (mul_le_mul_of_nonneg_left hk6_ge (nat_div_S_nonneg h))
          have hsp : (((dotLoLoop aRest bRest rest (acc + pMulLo h (lo - B)) : Nat) : ℝ) - (acc : ℝ)) / S =
              (((dotLoLoop aRest bRest rest (acc + pMulLo h (lo - B)) : Nat) : ℝ) - ((acc + pMulLo h (lo - B) : Nat) : ℝ)) / S +
              ((pMulLo h (lo - B) : Nat) : ℝ) / S := by push_cast; ring
          linarith only [hih, hterm, hsp]
        · have hlo_ge' : ¬B ≤ (iSub (iMul a1 b1) (iMul a2 b2)).lo := hlo_ge
          simp only [ble_of_not_le hlo_ge', Bool.false_eq_true, ↓reduceIte] at hres_pos ⊢
          set d := pMulHi h (B - lo)
          by_cases hd_le : d ≤ acc
          · simp only [ble_of_le hd_le, ↓reduceIte] at hres_pos ⊢
            have hih := ih (by simp at hlenA; exact hlenA) (by simp at hlenB; exact hlenB) hres_pos hrest_pts
            have hterm : -((d : ℝ) / S) ≤ (toReal s1 - toReal s0) * k6 t α (toReal ((s0 + s1) / 2)) := by
              rw [hh_eq]
              have hlo_leB : lo ≤ B := le_of_not_ge hlo_ge
              have hlo_eq : toReal lo = -(((B - lo : Nat) : ℝ) / S) := by
                conv_lhs => rw [(Nat.sub_sub_self hlo_leB).symm]
                rw [toReal_B_sub (Nat.sub_le B lo)]
              rw [hlo_eq] at hk6_ge
              have h1 : ((h : ℝ) / S) * (-(((B - lo : Nat) : ℝ) / S)) ≤ ((h : ℝ) / S) * k6 t α (toReal ((s0 + s1) / 2)) :=
                mul_le_mul_of_nonneg_left hk6_ge (nat_div_S_nonneg h)
              have h2 := le_pMulHi h (B - lo)
              linarith only [h1, h2]
            have hsp : (((dotLoLoop aRest bRest rest (acc - d) : Nat) : ℝ) - (acc : ℝ)) / S =
                (((dotLoLoop aRest bRest rest (acc - d) : Nat) : ℝ) - ((acc - d : Nat) : ℝ)) / S - ((d : ℝ) / S) := by
              rw [Nat.cast_sub hd_le]; ring
            linarith only [hih, hterm, hsp]
          · simp only [ble_of_not_le hd_le, Bool.false_eq_true, ↓reduceIte] at hres_pos
            exact absurd hres_pos (Nat.lt_irrefl 0)

private lemma bandsCover_exists {cur tgt : Nat} {bands : List (Iv × List (Nat × Nat × List Nat))}
    (hc : bandsCover cur tgt bands = true) (hlt : cur < tgt)
    {t : ℝ} (ht0 : toReal cur ≤ t) (ht1 : t ≤ toReal tgt) :
    ∃ b ∈ bands, cur ≤ b.1.lo ∧ b.1.lo < b.1.hi ∧ InIv t b.1 := by
  induction bands generalizing cur with
  | nil =>
    dsimp only [bandsCover] at hc
    have : cur = tgt := beq_iff_eq.mp hc
    omega
  | cons b rest ih =>
    rcases b with ⟨tb, rows⟩
    dsimp only [bandsCover] at hc
    have h1 := Bool.and_eq_true_iff.mp hc
    have h2 := Bool.and_eq_true_iff.mp h1.1
    have hlo : tb.lo = cur := beq_iff_eq.mp h2.1
    have hlt_tb : tb.lo + 1 ≤ tb.hi := Nat.ble_eq.mp h2.2
    cases rest with
    | nil =>
      dsimp only [bandsCover] at h1
      have hhi : tb.hi = tgt := beq_iff_eq.mp h1.2
      exact ⟨(tb, rows), List.mem_cons_self, hlo.ge, Nat.lt_of_succ_le hlt_tb, ⟨by rwa [hlo], by rwa [hhi]⟩⟩
    | cons b2 rest2 =>
      by_cases hle : t ≤ toReal tb.hi
      · exact ⟨(tb, rows), List.mem_cons_self, hlo.ge, Nat.lt_of_succ_le hlt_tb, ⟨by rwa [hlo], hle⟩⟩
      · push Not at hle
        have hlt2 : tb.hi < tgt := by
          have : toReal tb.hi < toReal tgt := lt_of_lt_of_le hle ht1
          dsimp only [toReal] at this
          have hR : (tb.hi : ℝ) < (tgt : ℝ) := by
            have := (div_lt_div_iff_of_pos_right S_pos).mp this; linarith
          exact_mod_cast hR
        have ⟨b', hb', hge', hlt', hin⟩ := ih h1.2 hlt2 hle.le
        exact ⟨b', List.mem_cons_of_mem _ hb', le_trans (le_trans hlo.ge (Nat.le_of_lt (Nat.lt_of_succ_le hlt_tb))) hge', hlt', hin⟩

private lemma rowsCoverA_exists {cur tgt : Nat} {aList cList : List Iv}
    {rows : List (Nat × Nat × List Nat)}
    (hc : rowsCoverA cur tgt aList cList rows = true) (hlt : cur < tgt)
    {α : ℝ} (hα0 : toReal cur ≤ α) (hα1 : α ≤ toReal tgt) :
    ∃ (ai ci : Nat) (idxs : List Nat) (a_iv c_iv : Iv),
      (ai, ci, idxs) ∈ rows ∧ aList[ai]? = some a_iv ∧ cList[ci]? = some c_iv ∧
      InIv α a_iv ∧ InIv α c_iv := by
  induction rows generalizing cur with
  | nil =>
    dsimp only [rowsCoverA] at hc
    have : cur = tgt := beq_iff_eq.mp hc
    omega
  | cons r rest ih =>
    rcases r with ⟨ai, ci, idxs⟩
    dsimp only [rowsCoverA] at hc
    cases ha : aList[ai]? with
    | none => simp [ha] at hc
    | some a_iv =>
      cases hci : cList[ci]? with
      | none => simp [ha, hci] at hc
      | some c_iv =>
        simp only [ha, hci] at hc
        have h1 := Bool.and_eq_true_iff.mp hc
        have h2 := Bool.and_eq_true_iff.mp h1.1
        have h3 := Bool.and_eq_true_iff.mp h2.1
        have h4 := Bool.and_eq_true_iff.mp h3.1
        have hlo : a_iv.lo = cur := beq_iff_eq.mp h4.1
        have hclo : c_iv.lo ≤ a_iv.lo := Nat.ble_eq.mp h3.2
        have hchi : a_iv.hi ≤ c_iv.hi := Nat.ble_eq.mp h2.2
        cases rest with
        | nil =>
          dsimp only [rowsCoverA] at h1
          have hhi : a_iv.hi = tgt := beq_iff_eq.mp h1.2
          have ha_in : InIv α a_iv := ⟨by rwa [hlo], by rwa [hhi]⟩
          have hc_in : InIv α c_iv := ⟨le_trans (toReal_mono hclo) ha_in.1, le_trans ha_in.2 (toReal_mono hchi)⟩
          exact ⟨ai, ci, idxs, a_iv, c_iv, List.mem_cons_self, ha, hci, ha_in, hc_in⟩
        | cons r2 rest2 =>
          by_cases hle : α ≤ toReal a_iv.hi
          · have ha_in : InIv α a_iv := ⟨by rwa [hlo], hle⟩
            have hc_in : InIv α c_iv := ⟨le_trans (toReal_mono hclo) ha_in.1, le_trans ha_in.2 (toReal_mono hchi)⟩
            exact ⟨ai, ci, idxs, a_iv, c_iv, List.mem_cons_self, ha, hci, ha_in, hc_in⟩
          · push Not at hle
            have hlt2 : a_iv.hi < tgt := by
              have : toReal a_iv.hi < toReal tgt := lt_of_lt_of_le hle hα1
              dsimp only [toReal] at this
              have hR : (a_iv.hi : ℝ) < (tgt : ℝ) := by
                have := (div_lt_div_iff_of_pos_right S_pos).mp this; linarith
              exact_mod_cast hR
            have ⟨ai', ci', idxs', a', c', hm, ha', hc', hain', hcin'⟩ :=
              ih h1.2 hlt2 hle.le
            exact ⟨ai', ci', idxs', a', c', List.mem_cons_of_mem _ hm, ha', hc', hain', hcin'⟩

private lemma leavesCover_exists {cur tgt : Nat} {tList : List Iv} {idxs : List Nat}
    (hc : leavesCover cur tgt tList idxs = true) (hlt : cur < tgt)
    {t : ℝ} (ht0 : toReal cur ≤ t) (ht1 : t ≤ toReal tgt) :
    ∃ (idx : Nat) (t_iv : Iv), idx ∈ idxs ∧ tList[idx]? = some t_iv ∧ InIv t t_iv := by
  induction idxs generalizing cur with
  | nil =>
    dsimp only [leavesCover] at hc
    have : cur = tgt := beq_iff_eq.mp hc
    omega
  | cons idx rest ih =>
    dsimp only [leavesCover] at hc
    cases ht_l : tList[idx]? with
    | none => simp [ht_l] at hc
    | some t_iv =>
      simp only [ht_l] at hc
      have h1 := Bool.and_eq_true_iff.mp hc
      have h2 := Bool.and_eq_true_iff.mp h1.1
      have hlo : t_iv.lo = cur := beq_iff_eq.mp h2.1
      cases rest with
      | nil =>
        dsimp only [leavesCover] at h1
        have hhi : t_iv.hi = tgt := beq_iff_eq.mp h1.2
        exact ⟨idx, t_iv, List.mem_cons_self, ht_l, ⟨by rwa [hlo], by rwa [hhi]⟩⟩
      | cons i2 rest2 =>
        by_cases hle : t ≤ toReal t_iv.hi
        · exact ⟨idx, t_iv, List.mem_cons_self, ht_l, ⟨by rwa [hlo], hle⟩⟩
        · push Not at hle
          have hlt2 : t_iv.hi < tgt := by
            have : toReal t_iv.hi < toReal tgt := lt_of_lt_of_le hle ht1
            dsimp only [toReal] at this
            have hR : (t_iv.hi : ℝ) < (tgt : ℝ) := by
              have := (div_lt_div_iff_of_pos_right S_pos).mp this; linarith
            exact_mod_cast hR
          have ⟨idx', t', hm, hl, hin⟩ := ih h1.2 hlt2 hle.le
          exact ⟨idx', t', List.mem_cons_of_mem _ hm, hl, hin⟩

private lemma checkLeaves_mem {segs : List (Nat × Nat)} {aTab : List (Iv × Iv)}
    {bTabs : List (List (Iv × Iv))} {thr : Nat} {idxs : List Nat}
    (hok : checkLeaves segs aTab bTabs thr idxs = true) {idx : Nat} (hmem : idx ∈ idxs) :
    ∃ bTab, bTabs[idx]? = some bTab ∧ thr ≤ dotLoLoop aTab bTab segs B := by
  induction idxs with
  | nil => exact absurd hmem (List.not_mem_nil)
  | cons i rest ih =>
    dsimp only [checkLeaves] at hok
    cases hb : bTabs[i]? with
    | none => simp [hb] at hok
    | some bTab =>
      simp only [hb] at hok
      split at hok
      · rename_i hble
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact ⟨bTab, hb, Nat.ble_eq.mp hble⟩
        · exact ih hok hrest
      · exact absurd hok (by decide)

/-- Full soundness of `checkRegion`: if `checkRegion ... = true`, then `0 ≤ H t α` on
    `[toReal tLo, toReal tHi] × ([toReal aLo, toReal aHi] ∩ (1, 2))`! -/
lemma checkRegion_sound {A_s B_s tLo tHi aLo aHi : Nat}
    {segs : List (Nat × Nat)} {tList aList cList : List Iv}
    {bands : List (Iv × List (Nat × Nat × List Nat))}
    (hok : checkRegion A_s B_s tLo tHi aLo aHi segs tList aList cList bands = true)
    {t α : ℝ} (ht0 : toReal tLo ≤ t) (ht1 : t ≤ toReal tHi)
    (hα : α ∈ Ioo (1 : ℝ) 2) (hα0 : toReal aLo ≤ α) (hα1 : α ≤ toReal aHi) :
    0 ≤ H t α := by
  dsimp only [checkRegion] at hok
  -- Unpack top-level guards
  split at hok; · exact absurd hok (by decide)
  rename_i hdom
  have hA_lo : B - 10 * S ≤ A_s := by by_contra h; simp [ble_of_not_le h] at hdom
  have hA_hi : A_s ≤ B := by by_contra h; simp [ble_of_not_le h] at hdom
  have hB_lo : B ≤ B_s := by by_contra h; simp [ble_of_not_le h] at hdom
  have hB_hi : B_s ≤ B + 4 * S := by by_contra h; simp [ble_of_not_le h] at hdom
  have htLo_B : B ≤ tLo := by by_contra h; simp [ble_of_not_le h] at hdom
  have htLo_hi : tLo + 1 ≤ tHi := by by_contra h; simp [ble_of_not_le h] at hdom
  have htHi_10 : tHi ≤ B + 10 * S := by by_contra h; simp [ble_of_not_le h] at hdom
  have haLo_1 : B + S ≤ aLo := by by_contra h; simp [ble_of_not_le h] at hdom
  have haLo_hi : aLo + 1 ≤ aHi := by by_contra h; simp [ble_of_not_le h] at hdom
  have haHi_2 : aHi ≤ B + 2 * S := by by_contra h; simp [ble_of_not_le h] at hdom
  split at hok; · exact absurd hok (by decide)
  rename_i hcov
  have hsegs_cov : segsCover A_s B_s segs = true := by
    by_contra h; simp only [Bool.not_eq_true] at h
    simp only [h, Bool.not_false, Bool.true_or, not_true_eq_false] at hcov
  have hbands_cov : bandsCover tLo tHi bands = true := by
    by_contra h; simp only [Bool.not_eq_true] at h
    simp only [h, Bool.not_false, Bool.or_true, not_true_eq_false] at hcov
  split at hok; · exact absurd hok (by decide)
  rename_i ht_all
  have ht_ok : ∀ t_iv ∈ tList, B ≤ t_iv.lo ∧ t_iv.lo ≤ t_iv.hi ∧ t_iv.hi ≤ B + 10 * S := by
    have hall : tList.all (fun t_iv => Nat.ble B t_iv.lo && Nat.ble t_iv.lo t_iv.hi && Nat.ble t_iv.hi (B + 10 * S)) = true := by
      by_contra h; simp only [Bool.not_eq_true] at h; simp only [h, Bool.not_false, not_true_eq_false] at ht_all
    intro t_iv hm
    have h1 := List.all_eq_true.mp hall t_iv hm
    have h2 := Bool.and_eq_true_iff.mp h1
    have h3 := Bool.and_eq_true_iff.mp h2.1
    exact ⟨Nat.ble_eq.mp h3.1, Nat.ble_eq.mp h3.2, Nat.ble_eq.mp h2.2⟩
  split at hok; · exact absurd hok (by decide)
  rename_i ha_all
  have ha_ok : ∀ a_iv ∈ aList, B + S ≤ a_iv.lo ∧ a_iv.lo ≤ a_iv.hi ∧ a_iv.hi ≤ B + 2 * S := by
    have hall : aList.all (fun a_iv => Nat.ble (B + S) a_iv.lo && Nat.ble a_iv.lo a_iv.hi && Nat.ble a_iv.hi (B + 2 * S)) = true := by
      by_contra h; simp only [Bool.not_eq_true] at h; simp only [h, Bool.not_false, not_true_eq_false] at ha_all
    intro a_iv hm
    have h1 := List.all_eq_true.mp hall a_iv hm
    have h2 := Bool.and_eq_true_iff.mp h1
    have h3 := Bool.and_eq_true_iff.mp h2.1
    exact ⟨Nat.ble_eq.mp h3.1, Nat.ble_eq.mp h3.2, Nat.ble_eq.mp h2.2⟩
  split at hok; · exact absurd hok (by decide)
  rename_i hc_all
  have hc_ok : ∀ c_iv ∈ cList, B + S ≤ c_iv.lo ∧ c_iv.lo ≤ c_iv.hi ∧ c_iv.hi ≤ B + 2 * S := by
    have hall : cList.all (fun c_iv => Nat.ble (B + S) c_iv.lo && Nat.ble c_iv.lo c_iv.hi && Nat.ble c_iv.hi (B + 2 * S)) = true := by
      by_contra h; simp only [Bool.not_eq_true] at h; simp only [h, Bool.not_false, not_true_eq_false] at hc_all
    intro c_iv hm
    have h1 := List.all_eq_true.mp hall c_iv hm
    have h2 := Bool.and_eq_true_iff.mp h1
    have h3 := Bool.and_eq_true_iff.mp h2.1
    exact ⟨Nat.ble_eq.mp h3.1, Nat.ble_eq.mp h3.2, Nat.ble_eq.mp h2.2⟩
  set rTab := segs.map fun (s0, s1) => let m := (s0 + s1) / 2; iExp ⟨m, m⟩
  set bTabs := tList.map fun t_iv => rTab.map fun r => evalB t_iv r
  set aSC := aList.map fun a_iv => iSinCosPos (iPosMul a_iv thIv)
  set cSC := cList.map fun c_iv => iSinCosPos (iPosMul c_iv thIv)
  split at hok; · exact absurd hok (by decide)
  rename_i haSC_chk
  have haSC_ok : ∀ p ∈ aSC, B ≤ p.1.lo ∧ B ≤ p.2.lo := by
    have hall : aSC.all (fun (sp, cp) => Nat.ble B sp.lo && Nat.ble B cp.lo) = true := by
      by_contra h; simp only [Bool.not_eq_true] at h; simp only [h, Bool.not_false, not_true_eq_false] at haSC_chk
    intro p hm
    have h1 := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hall p hm)
    exact ⟨Nat.ble_eq.mp h1.1, Nat.ble_eq.mp h1.2⟩
  split at hok; · exact absurd hok (by decide)
  rename_i hcSC_chk
  have hcSC_ok : ∀ p ∈ cSC, B ≤ p.2.lo := by
    have hall : cSC.all (fun (_, cp) => Nat.ble B cp.lo) = true := by
      by_contra h; simp only [Bool.not_eq_true] at h; simp only [h, Bool.not_false, not_true_eq_false] at hcSC_chk
    intro p hm
    exact Nat.ble_eq.mp (List.all_eq_true.mp hall p hm)
  set aTabs := (aList.zip aSC).map fun (a_iv, (sp, cp)) =>
    (segs.zip rTab).map fun ((s0, s1), r) => evalA a_iv sp cp ((s0 + s1) / 2) r
  set cInfo := (cList.zip cSC).map fun (c_iv, (_, cp)) => (c_iv, cp.lo - B)
  -- Pick covering band (tb, rows) containing t
  have ⟨⟨tb, rows⟩, hband_mem, htb_ge_tLo, htb_lt, htb_in⟩ :=
    bandsCover_exists hbands_cov (by omega) ht0 ht1
  dsimp only at htb_ge_tLo htb_lt htb_in
  have hband_ok := List.all_eq_true.mp hok (tb, rows) hband_mem
  dsimp only at hband_ok
  split at hband_ok; · exact absurd hband_ok (by decide)
  rename_i hrows_cov_chk
  have hrows_cov : rowsCoverA aLo aHi aList cList rows = true := by
    by_contra h; simp only [Bool.not_eq_true] at h; simp only [h, Bool.not_false, not_true_eq_false] at hrows_cov_chk
  -- Pick covering row (ai, ci, idxs) containing α
  have ⟨ai, ci, idxs, a_iv, c_iv, hrow_mem, hai_get, hci_get, ha_in, hc_in⟩ :=
    rowsCoverA_exists hrows_cov (by omega) hα0 hα1
  have hrow_ok := List.all_eq_true.mp hband_ok (ai, ci, idxs) hrow_mem
  dsimp only at hrow_ok
  split at hrow_ok; · exact absurd hrow_ok (by decide)
  rename_i hleaves_cov_chk
  have hleaves_cov : leavesCover tb.lo tb.hi tList idxs = true := by
    by_contra h; simp only [Bool.not_eq_true] at h; simp only [h, Bool.not_false, not_true_eq_false] at hleaves_cov_chk
  -- Pick covering leaf idx containing t
  have ⟨idx, t_iv, hidx_mem, hidx_get, ht_in⟩ :=
    leavesCover_exists hleaves_cov htb_lt htb_in.1 htb_in.2
  -- Extract aTab, me, bTab and dotLoLoop lower bound
  set te := tailErrHi tb.lo A_s B_s
  set cErrs := cInfo.map fun (c_iv, cp_lo_u) => sumSegErr c_iv cp_lo_u tb segs 0
  have hai_lt : ai < aList.length := by
    by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hai_get; cases hai_get
  have hci_lt : ci < cList.length := by
    by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hci_get; cases hci_get
  have hidx_lt : idx < tList.length := by
    by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hidx_get; cases hidx_get
  have ha_eq : aList[ai] = a_iv := Option.some.inj (by rwa [List.getElem?_eq_getElem hai_lt] at hai_get)
  have hc_eq : cList[ci] = c_iv := Option.some.inj (by rwa [List.getElem?_eq_getElem hci_lt] at hci_get)
  have ht_eq : tList[idx] = t_iv := Option.some.inj (by rwa [List.getElem?_eq_getElem hidx_lt] at hidx_get)
  have haSC_len : aSC.length = aList.length := by simp only [aSC, List.length_map]
  have hcSC_len : cSC.length = cList.length := by simp only [cSC, List.length_map]
  have hrTab_len : rTab.length = segs.length := by simp only [rTab, List.length_map]
  have haTabs_get : aTabs[ai]? = some ((segs.zip rTab).map fun ((s0, s1), r) =>
      evalA a_iv (iSinCosPos (iPosMul a_iv thIv)).1 (iSinCosPos (iPosMul a_iv thIv)).2 ((s0 + s1) / 2) r) := by
    have hlt : ai < aTabs.length := by simp [aTabs, aSC, hai_lt]
    rw [List.getElem?_eq_getElem hlt]
    simp [aTabs, aSC, ha_eq]
  have hcErrs_get : cErrs[ci]? = some (sumSegErr c_iv ((iSinCosPos (iPosMul c_iv thIv)).2.lo - B) tb segs 0) := by
    have hlt : ci < cErrs.length := by simp [cErrs, cInfo, cSC, hci_lt]
    rw [List.getElem?_eq_getElem hlt]
    simp [cErrs, cInfo, cSC, hc_eq]
  rw [haTabs_get, hcErrs_get] at hrow_ok
  dsimp only at hrow_ok
  have ⟨bTab, hbTab_get, hdot_ge⟩ := checkLeaves_mem hrow_ok hidx_mem
  have hbTab_eq : bTab = rTab.map (fun r => evalB t_iv r) := by
    have hlt : idx < bTabs.length := by simp [bTabs, hidx_lt]
    have hget : bTabs[idx]? = some (rTab.map fun r => evalB t_iv r) := by
      rw [List.getElem?_eq_getElem hlt]; simp [bTabs, ht_eq]
    rw [hget] at hbTab_get; exact (Option.some.inj hbTab_get).symm
  -- Gather interval properties for a_iv, c_iv, t_iv
  have ha_dom := ha_ok a_iv (ha_eq ▸ List.getElem_mem hai_lt)
  have hc_dom := hc_ok c_iv (hc_eq ▸ List.getElem_mem hci_lt)
  have ht_dom := ht_ok t_iv (ht_eq ▸ List.getElem_mem hidx_lt)
  have ha_sc_mem : iSinCosPos (iPosMul a_iv thIv) ∈ aSC := by
    dsimp only [aSC]; exact List.mem_map_of_mem (ha_eq ▸ List.getElem_mem hai_lt)
  have hc_sc_mem : iSinCosPos (iPosMul c_iv thIv) ∈ cSC := by
    dsimp only [cSC]; exact List.mem_map_of_mem (hc_eq ▸ List.getElem_mem hci_lt)
  have ha_sc_ge := haSC_ok _ ha_sc_mem
  have hc_sc_ge := hcSC_ok _ hc_sc_mem
  have ha_B : InIvB α a_iv (2 * S) := ⟨le_trans (Nat.sub_le B _) (le_trans (Nat.le_add_right B S) ha_dom.1), ha_dom.2.2, ha_in⟩
  have hc_B : InIvB α c_iv (2 * S) := ⟨le_trans (Nat.sub_le B _) (le_trans (Nat.le_add_right B S) hc_dom.1), hc_dom.2.2, hc_in⟩
  have ht_B : InIvB t t_iv (10 * S) := ⟨le_trans (Nat.sub_le B _) ht_dom.1, ht_dom.2.2, ht_in⟩
  have ha_sc := iSinCosPos_sound
    (iPosMul_sound ha_B thIv_sound (le_trans (Nat.le_add_right B S) ha_dom.1) (by dsimp [thIv]; exact Nat.le_add_right B _)).2.2
    (by dsimp [iPosMul]; exact Nat.le_add_right B _)
  have hc_sc := iSinCosPos_sound
    (iPosMul_sound hc_B thIv_sound (le_trans (Nat.le_add_right B S) hc_dom.1) (by dsimp [thIv]; exact Nat.le_add_right B _)).2.2
    (by dsimp [iPosMul]; exact Nat.le_add_right B _)
  have hcp_c_le : (((iSinCosPos (iPosMul c_iv thIv)).2.lo - B : Nat) : ℝ) / S ≤ Real.cos (α * (Real.pi / 6)) := by
    have h1 := hc_sc.2.2.2.1
    rwa [show (iSinCosPos (iPosMul c_iv thIv)).2.lo = B + ((iSinCosPos (iPosMul c_iv thIv)).2.lo - B) by omega,
      toReal_B_add] at h1
  -- Apply dotLoLoop_sound
  set aTab := (segs.zip rTab).map fun ((s0, s1), r) =>
    evalA a_iv (iSinCosPos (iPosMul a_iv thIv)).1 (iSinCosPos (iPosMul a_iv thIv)).2 ((s0 + s1) / 2) r
  have hsegs_b := segsCover_bounds hsegs_cov
  have hres_pos : 0 < dotLoLoop aTab bTab segs B := lt_of_lt_of_le (Nat.zero_lt_succ _) hdot_ge
  have hdot := dotLoLoop_sound (t := t) (α := α) (aTab := aTab) (bTab := bTab) (segs := segs) (acc := B)
    (by simp [aTab, hrTab_len]) (by rw [hbTab_eq]; simp [hrTab_len]) hres_pos (by
      intro i hi
      have hpmem : segs[i] ∈ segs := List.getElem_mem hi
      have hp := hsegs_b.2 segs[i] hpmem
      set s0 := segs[i].1; set s1 := segs[i].2; set m := (s0 + s1) / 2
      have hm_lo : B - 10 * S ≤ m := by dsimp [m]; omega
      have hm_hi : m ≤ B + 4 * S := by dsimp [m]; omega
      have hrm : InIvB (Real.exp (toReal m)) (iExp ⟨m, m⟩) (100 * S) :=
        (iExp_sound (x := toReal m) (ix := ⟨m, m⟩) ⟨le_refl _, le_refl _⟩ hm_hi).mono
          (by decide +kernel)
      have hrm0 : B ≤ (iExp ⟨m, m⟩).lo := expPtLo_ge_B m
      have hA_pt := evalA_sound ha_B (le_trans (Nat.le_add_right B S) ha_dom.1) ha_sc.1 ha_sc_ge.1 ha_sc.2 ha_sc_ge.2 hm_lo hm_hi hrm hrm0
      have hB_pt := evalB_sound ht_B ht_dom.1 hrm hrm0
      have ha_idx : aTab[i]'(by simp [aTab, hrTab_len]; exact hi) =
          evalA a_iv (iSinCosPos (iPosMul a_iv thIv)).1 (iSinCosPos (iPosMul a_iv thIv)).2 m (iExp ⟨m, m⟩) := by
        simp [aTab, rTab, s0, s1, m]
      have hb_idx : bTab[i]'(by rw [hbTab_eq]; simp [hrTab_len]; exact hi) =
          evalB t_iv (iExp ⟨m, m⟩) := by
        simp [hbTab_eq, rTab, s0, s1, m]
      dsimp only
      rw [ha_idx, hb_idx]
      exact ⟨hp.2.1, hA_pt.1, hA_pt.2, hB_pt.1, hB_pt.2⟩)
  -- Combine H_eq_integral_k6, split integral into Iic A_s + Ioc A_s B_s + Ioi B_s, tailErrHi_sound, segs_midpoint_err_le, hdot
  have ht_nn : 0 ≤ t := le_trans (by rw [show tLo = B + (tLo - B) by omega, toReal_B_add]; exact nat_div_S_nonneg _) ht0
  have htail := tailErrHi_sound (t := t) (α := α) (t0_o := tb.lo) (A_s := A_s) (B_s := B_s)
    (le_trans htLo_B htb_ge_tLo) htb_in.1 hα hA_hi hB_lo
  have hmid := segs_midpoint_err_le hA_lo hB_hi hc_in hc_dom.1 hc_dom.2.2 hcp_c_le htb_in (le_trans htLo_B htb_ge_tLo) hsegs_b.2
  have hsplit_int : H t α = (∫ s in Iic (toReal A_s), k6 t α s) +
      (segs.map fun (s0, s1) => ∫ s in Ioc (toReal s0) (toReal s1), k6 t α s).sum +
      (∫ s in Ioi (toReal B_s), k6 t α s) := by
    rw [H_eq_integral_k6 ht_nn hα, ← integral_Ioc_add_of_segsCover ht_nn hα hsegs_cov]
    have hint : Integrable (k6 t α) := Complex.reCLM.integrable_comp (integrable_K6 ht_nn hα)
    have hAB : toReal A_s ≤ toReal B_s := toReal_mono (by omega)
    have hu1 : Iic (toReal A_s) ∪ Ioc (toReal A_s) (toReal B_s) = Iic (toReal B_s) :=
      Set.Iic_union_Ioc_eq_Iic hAB
    have hd1 : Disjoint (Iic (toReal A_s)) (Ioc (toReal A_s) (toReal B_s)) :=
      Set.Iic_disjoint_Ioc (le_refl _)
    have hu2 : Iic (toReal B_s) ∪ Ioi (toReal B_s) = univ := Iic_union_Ioi
    have hd2 : Disjoint (Iic (toReal B_s)) (Ioi (toReal B_s)) := Set.Iic_disjoint_Ioi (le_refl _)
    rw [← setIntegral_univ, ← hu2,
      setIntegral_union hd2 measurableSet_Ioi hint.integrableOn hint.integrableOn,
      ← hu1, setIntegral_union hd1 measurableSet_Ioc hint.integrableOn hint.integrableOn]
  set me := sumSegErr c_iv ((iSinCosPos (iPosMul c_iv thIv)).2.lo - B) tb segs 0
  have hdot_lb : ((te + me + 1 : Nat) : ℝ) / S ≤
      (((dotLoLoop aTab bTab segs B : Nat) : ℝ) - (B : ℝ)) / S := by
    have h1 : B + (te + me + 1) ≤ dotLoLoop aTab bTab segs B := by
      rwa [← Nat.add_assoc, ← Nat.add_assoc]
    have h1R : (B : ℝ) + ((te + me + 1 : Nat) : ℝ) ≤ (dotLoLoop aTab bTab segs B : ℝ) := by exact_mod_cast h1
    exact (div_le_div_iff_of_pos_right S_pos).mpr (by linarith only [h1R])
  have hsum_pos : ((te : ℝ) / S) + ((me : ℝ) / S) < ((te + me + 1 : Nat) : ℝ) / S := by
    have h1 : ((te + me + 1 : Nat) : ℝ) / S = ((te : ℝ) / S) + ((me : ℝ) / S) + 1 / (S : ℝ) := by push_cast; ring
    have hpos : (0 : ℝ) < 1 / (S : ℝ) := one_div_pos.mpr S_pos
    linarith only [h1, hpos]
  have hle_left := neg_abs_le (∫ s in Iic (toReal A_s), k6 t α s)
  have hle_right := neg_abs_le (∫ s in Ioi (toReal B_s), k6 t α s)
  have hle_mid := neg_abs_le ((segs.map fun (s0, s1) => ∫ s in Ioc (toReal s0) (toReal s1), k6 t α s).sum -
    (segs.map fun (s0, s1) => (toReal s1 - toReal s0) * k6 t α (toReal ((s0 + s1) / 2))).sum)
  rw [hsplit_int]
  linarith only [htail, hmid, hdot, hdot_lb, hsum_pos, hle_left, hle_right, hle_mid]



/-! ### Section 5: Verified Certificates (`t ≥ 10` Analytical Tail + 6 Compact Regions) & Main Theorem -/

def tail16Wits : List (Nat × Nat × Nat × Nat × Nat × Nat) := [
  (67108864, 71303168, 105942448, 108007600, 286970, 75110410),
  (71303168, 75497472, 103939050, 103652298, 1027440, 76466191),
  (75497472, 79691776, 101993729, 99075991, 2085669, 77795123),
  (79691776, 83886080, 100103214, 94389371, 3367723, 79098248),
  (83886080, 88080384, 98264500, 89665081, 4807198, 80376551),
  (88080384, 92274688, 96474824, 84951355, 6356308, 81630959),
  (92274688, 96468992, 94731638, 80280339, 7980183, 82862349),
  (96468992, 100663296, 93032589, 75673355, 9653090, 84071550),
  (100663296, 104857600, 91375496, 71144323, 11355862, 85259349),
  (104857600, 109051904, 89758337, 66702035, 13074142, 86426489),
  (109051904, 113246208, 88179232, 62351697, 14797122, 87573677),
  (113246208, 117440512, 86636431, 58096008, 16516651, 88701583),
  (117440512, 121634816, 85128303, 53935889, 18226586, 89810846),
  (121634816, 125829120, 83653324, 49871015, 19922310, 90902071),
  (125829120, 130023424, 82210067, 45900198, 21600377, 91975836),
  (130023424, 134217728, 80797197, 42021646, 23258248, 93032690)
]

theorem tail16_ok : checkTail16 tail16Wits = true := by decide +kernel

def reg1_segs : List (Nat × Nat) := [(1180591620716941541376, 1180591620716975095808), (1180591620716975095808, 1180591620717008650240), (1180591620717008650240, 1180591620717042204672), (1180591620717042204672, 1180591620717075759104), (1180591620717075759104, 1180591620717109313536), (1180591620717109313536, 1180591620717142867968), (1180591620717142867968, 1180591620717159645184), (1180591620717159645184, 1180591620717176422400), (1180591620717176422400, 1180591620717193199616), (1180591620717193199616, 1180591620717209976832), (1180591620717209976832, 1180591620717226754048), (1180591620717226754048, 1180591620717243531264), (1180591620717243531264, 1180591620717251919872), (1180591620717251919872, 1180591620717260308480), (1180591620717260308480, 1180591620717268697088), (1180591620717268697088, 1180591620717277085696), (1180591620717277085696, 1180591620717285474304), (1180591620717285474304, 1180591620717293862912), (1180591620717293862912, 1180591620717302251520), (1180591620717302251520, 1180591620717310640128), (1180591620717310640128, 1180591620717319028736), (1180591620717319028736, 1180591620717323223040), (1180591620717323223040, 1180591620717327417344), (1180591620717327417344, 1180591620717331611648), (1180591620717331611648, 1180591620717335805952), (1180591620717335805952, 1180591620717340000256), (1180591620717340000256, 1180591620717344194560), (1180591620717344194560, 1180591620717348388864), (1180591620717348388864, 1180591620717352583168), (1180591620717352583168, 1180591620717356777472), (1180591620717356777472, 1180591620717360971776), (1180591620717360971776, 1180591620717365166080), (1180591620717365166080, 1180591620717369360384), (1180591620717369360384, 1180591620717373554688), (1180591620717373554688, 1180591620717377748992), (1180591620717377748992, 1180591620717381943296), (1180591620717381943296, 1180591620717386137600), (1180591620717386137600, 1180591620717390331904), (1180591620717390331904, 1180591620717394526208), (1180591620717394526208, 1180591620717398720512), (1180591620717398720512, 1180591620717402914816), (1180591620717402914816, 1180591620717407109120), (1180591620717407109120, 1180591620717411303424), (1180591620717411303424, 1180591620717415497728), (1180591620717415497728, 1180591620717417594880), (1180591620717417594880, 1180591620717419692032), (1180591620717419692032, 1180591620717421789184), (1180591620717421789184, 1180591620717423886336), (1180591620717423886336, 1180591620717425983488), (1180591620717425983488, 1180591620717428080640), (1180591620717428080640, 1180591620717430177792), (1180591620717430177792, 1180591620717432274944), (1180591620717432274944, 1180591620717434372096), (1180591620717434372096, 1180591620717436469248), (1180591620717436469248, 1180591620717438566400), (1180591620717438566400, 1180591620717440663552), (1180591620717440663552, 1180591620717442760704), (1180591620717442760704, 1180591620717444857856), (1180591620717444857856, 1180591620717446955008), (1180591620717446955008, 1180591620717449052160), (1180591620717449052160, 1180591620717451149312), (1180591620717451149312, 1180591620717453246464), (1180591620717453246464, 1180591620717455343616), (1180591620717455343616, 1180591620717457440768), (1180591620717457440768, 1180591620717459537920), (1180591620717459537920, 1180591620717461635072), (1180591620717461635072, 1180591620717463732224), (1180591620717463732224, 1180591620717465829376), (1180591620717465829376, 1180591620717467926528), (1180591620717467926528, 1180591620717470023680), (1180591620717470023680, 1180591620717471072256), (1180591620717471072256, 1180591620717472120832), (1180591620717472120832, 1180591620717473169408), (1180591620717473169408, 1180591620717474217984), (1180591620717474217984, 1180591620717475266560), (1180591620717475266560, 1180591620717476315136), (1180591620717476315136, 1180591620717477363712), (1180591620717477363712, 1180591620717478412288), (1180591620717478412288, 1180591620717479460864), (1180591620717479460864, 1180591620717480509440), (1180591620717480509440, 1180591620717481558016), (1180591620717481558016, 1180591620717482606592), (1180591620717482606592, 1180591620717483655168), (1180591620717483655168, 1180591620717484703744), (1180591620717484703744, 1180591620717485752320), (1180591620717485752320, 1180591620717486800896), (1180591620717486800896, 1180591620717487849472), (1180591620717487849472, 1180591620717488898048), (1180591620717488898048, 1180591620717489946624), (1180591620717489946624, 1180591620717490995200), (1180591620717490995200, 1180591620717492043776), (1180591620717492043776, 1180591620717493092352), (1180591620717493092352, 1180591620717494140928), (1180591620717494140928, 1180591620717495189504), (1180591620717495189504, 1180591620717496238080), (1180591620717496238080, 1180591620717497286656), (1180591620717497286656, 1180591620717498335232), (1180591620717498335232, 1180591620717499383808), (1180591620717499383808, 1180591620717500432384), (1180591620717500432384, 1180591620717501480960), (1180591620717501480960, 1180591620717502529536), (1180591620717502529536, 1180591620717503578112), (1180591620717503578112, 1180591620717504626688), (1180591620717504626688, 1180591620717505675264), (1180591620717505675264, 1180591620717506723840), (1180591620717506723840, 1180591620717507772416), (1180591620717507772416, 1180591620717508820992), (1180591620717508820992, 1180591620717509869568), (1180591620717509869568, 1180591620717510918144), (1180591620717510918144, 1180591620717511966720), (1180591620717511966720, 1180591620717513015296), (1180591620717513015296, 1180591620717514063872), (1180591620717514063872, 1180591620717515112448), (1180591620717515112448, 1180591620717516161024), (1180591620717516161024, 1180591620717517209600), (1180591620717517209600, 1180591620717518258176), (1180591620717518258176, 1180591620717519306752), (1180591620717519306752, 1180591620717520355328), (1180591620717520355328, 1180591620717521403904), (1180591620717521403904, 1180591620717522452480), (1180591620717522452480, 1180591620717523501056), (1180591620717523501056, 1180591620717524549632), (1180591620717524549632, 1180591620717525598208), (1180591620717525598208, 1180591620717526646784), (1180591620717526646784, 1180591620717527695360), (1180591620717527695360, 1180591620717528743936), (1180591620717528743936, 1180591620717529792512), (1180591620717529792512, 1180591620717530841088), (1180591620717530841088, 1180591620717531889664), (1180591620717531889664, 1180591620717532938240), (1180591620717532938240, 1180591620717533986816), (1180591620717533986816, 1180591620717535035392), (1180591620717535035392, 1180591620717536083968), (1180591620717536083968, 1180591620717537132544), (1180591620717537132544, 1180591620717538181120), (1180591620717538181120, 1180591620717539229696), (1180591620717539229696, 1180591620717540278272), (1180591620717540278272, 1180591620717541326848), (1180591620717541326848, 1180591620717542375424), (1180591620717542375424, 1180591620717543424000), (1180591620717543424000, 1180591620717544472576), (1180591620717544472576, 1180591620717545521152), (1180591620717545521152, 1180591620717546569728), (1180591620717546569728, 1180591620717547618304), (1180591620717547618304, 1180591620717548666880), (1180591620717548666880, 1180591620717549715456), (1180591620717549715456, 1180591620717550764032), (1180591620717550764032, 1180591620717551812608), (1180591620717551812608, 1180591620717552861184), (1180591620717552861184, 1180591620717553909760), (1180591620717553909760, 1180591620717554958336), (1180591620717554958336, 1180591620717556006912), (1180591620717556006912, 1180591620717557055488), (1180591620717557055488, 1180591620717558104064), (1180591620717558104064, 1180591620717559152640), (1180591620717559152640, 1180591620717560201216), (1180591620717560201216, 1180591620717561249792), (1180591620717561249792, 1180591620717562298368), (1180591620717562298368, 1180591620717563346944), (1180591620717563346944, 1180591620717564395520), (1180591620717564395520, 1180591620717565444096), (1180591620717565444096, 1180591620717566492672), (1180591620717566492672, 1180591620717567541248), (1180591620717567541248, 1180591620717568589824), (1180591620717568589824, 1180591620717569638400), (1180591620717569638400, 1180591620717570686976), (1180591620717570686976, 1180591620717571735552), (1180591620717571735552, 1180591620717572784128), (1180591620717572784128, 1180591620717573832704), (1180591620717573832704, 1180591620717574881280), (1180591620717574881280, 1180591620717575929856), (1180591620717575929856, 1180591620717576978432), (1180591620717576978432, 1180591620717578027008), (1180591620717578027008, 1180591620717579075584), (1180591620717579075584, 1180591620717581172736), (1180591620717581172736, 1180591620717583269888), (1180591620717583269888, 1180591620717585367040), (1180591620717585367040, 1180591620717587464192), (1180591620717587464192, 1180591620717589561344), (1180591620717589561344, 1180591620717591658496), (1180591620717591658496, 1180591620717593755648), (1180591620717593755648, 1180591620717595852800), (1180591620717595852800, 1180591620717597949952), (1180591620717597949952, 1180591620717600047104), (1180591620717600047104, 1180591620717602144256), (1180591620717602144256, 1180591620717604241408), (1180591620717604241408, 1180591620717608435712), (1180591620717608435712, 1180591620717612630016), (1180591620717612630016, 1180591620717616824320), (1180591620717616824320, 1180591620717621018624), (1180591620717621018624, 1180591620717625212928), (1180591620717625212928, 1180591620717629407232), (1180591620717629407232, 1180591620717631504384), (1180591620717631504384, 1180591620717633601536), (1180591620717633601536, 1180591620717635698688), (1180591620717635698688, 1180591620717637795840), (1180591620717637795840, 1180591620717639892992), (1180591620717639892992, 1180591620717641990144), (1180591620717641990144, 1180591620717644087296), (1180591620717644087296, 1180591620717646184448), (1180591620717646184448, 1180591620717648281600), (1180591620717648281600, 1180591620717650378752), (1180591620717650378752, 1180591620717652475904), (1180591620717652475904, 1180591620717654573056)]
def reg1_tList : List Iv := [⟨1180591620717411303424, 1180591620717428080640⟩, ⟨1180591620717428080640, 1180591620717444857856⟩, ⟨1180591620717411303424, 1180591620717444857856⟩, ⟨1180591620717411303424, 1180591620717419692032⟩, ⟨1180591620717419692032, 1180591620717428080640⟩, ⟨1180591620717428080640, 1180591620717436469248⟩, ⟨1180591620717436469248, 1180591620717444857856⟩, ⟨1180591620717411303424, 1180591620717415497728⟩, ⟨1180591620717415497728, 1180591620717419692032⟩, ⟨1180591620717419692032, 1180591620717423886336⟩, ⟨1180591620717423886336, 1180591620717428080640⟩, ⟨1180591620717428080640, 1180591620717432274944⟩, ⟨1180591620717432274944, 1180591620717436469248⟩, ⟨1180591620717444857856, 1180591620717461635072⟩, ⟨1180591620717461635072, 1180591620717470023680⟩, ⟨1180591620717470023680, 1180591620717474217984⟩, ⟨1180591620717474217984, 1180591620717476315136⟩, ⟨1180591620717476315136, 1180591620717478412288⟩, ⟨1180591620717474217984, 1180591620717478412288⟩, ⟨1180591620717470023680, 1180591620717478412288⟩, ⟨1180591620717476315136, 1180591620717477363712⟩, ⟨1180591620717477363712, 1180591620717478412288⟩, ⟨1180591620717461635072, 1180591620717478412288⟩, ⟨1180591620717444857856, 1180591620717453246464⟩, ⟨1180591620717453246464, 1180591620717461635072⟩]
def reg1_aList : List Iv := [⟨1180591620717478412288, 1180591620717480509440⟩, ⟨1180591620717480509440, 1180591620717482606592⟩, ⟨1180591620717482606592, 1180591620717484703744⟩, ⟨1180591620717484703744, 1180591620717486800896⟩, ⟨1180591620717486800896, 1180591620717490995200⟩, ⟨1180591620717490995200, 1180591620717495189504⟩, ⟨1180591620717495189504, 1180591620717499383808⟩, ⟨1180591620717499383808, 1180591620717503578112⟩, ⟨1180591620717503578112, 1180591620717507772416⟩, ⟨1180591620717507772416, 1180591620717511966720⟩, ⟨1180591620717511966720, 1180591620717516161024⟩, ⟨1180591620717516161024, 1180591620717520355328⟩, ⟨1180591620717520355328, 1180591620717524549632⟩, ⟨1180591620717524549632, 1180591620717528743936⟩, ⟨1180591620717528743936, 1180591620717532938240⟩, ⟨1180591620717532938240, 1180591620717537132544⟩, ⟨1180591620717537132544, 1180591620717541326848⟩, ⟨1180591620717541326848, 1180591620717545521152⟩]
def reg1_cList : List Iv := [⟨1180591620717478412288, 1180591620717495189504⟩, ⟨1180591620717495189504, 1180591620717511966720⟩, ⟨1180591620717511966720, 1180591620717528743936⟩, ⟨1180591620717528743936, 1180591620717545521152⟩]
def reg1_bands : List (Iv × List (Nat × Nat × List Nat)) := [(⟨1180591620717411303424, 1180591620717444857856⟩, [(0, 0, [0, 1]), (1, 0, [0, 1]), (2, 0, [2]), (3, 0, [2]), (4, 0, [0, 1]), (5, 0, [0, 1]), (6, 1, [0, 1]), (7, 1, [0, 1]), (8, 1, [0, 1]), (9, 1, [0, 1]), (10, 2, [0, 1]), (11, 2, [0, 1]), (12, 2, [0, 1]), (13, 2, [3, 4, 1]), (14, 3, [3, 4, 5, 6]), (15, 3, [3, 4, 5, 6]), (16, 3, [3, 4, 5, 6]), (17, 3, [7, 8, 9, 10, 11, 12, 6])]), (⟨1180591620717444857856, 1180591620717478412288⟩, [(0, 0, [13, 14, 15, 16, 17]), (1, 0, [13, 14, 15, 18]), (2, 0, [13, 14, 15, 18]), (3, 0, [13, 14, 19]), (4, 0, [13, 14, 15, 16, 20, 21]), (5, 0, [13, 14, 19]), (6, 1, [13, 14, 19]), (7, 1, [13, 22]), (8, 1, [13, 22]), (9, 1, [13, 22]), (10, 2, [13, 22]), (11, 2, [13, 22]), (12, 2, [13, 22]), (13, 2, [13, 22]), (14, 3, [13, 22]), (15, 3, [13, 22]), (16, 3, [13, 22]), (17, 3, [23, 24, 22])])]
theorem reg1_ok : checkRegion 1180591620716941541376 1180591620717654573056 1180591620717411303424 1180591620717478412288 1180591620717478412288 1180591620717545521152 reg1_segs reg1_tList reg1_aList reg1_cList reg1_bands = true := by decide +kernel

def reg2a1_segs : List (Nat × Nat) := [(1180591620716840878080, 1180591620716874432512), (1180591620716874432512, 1180591620716907986944), (1180591620716907986944, 1180591620716941541376), (1180591620716941541376, 1180591620716975095808), (1180591620716975095808, 1180591620717008650240), (1180591620717008650240, 1180591620717042204672), (1180591620717042204672, 1180591620717058981888), (1180591620717058981888, 1180591620717075759104), (1180591620717075759104, 1180591620717092536320), (1180591620717092536320, 1180591620717109313536), (1180591620717109313536, 1180591620717126090752), (1180591620717126090752, 1180591620717142867968), (1180591620717142867968, 1180591620717159645184), (1180591620717159645184, 1180591620717176422400), (1180591620717176422400, 1180591620717184811008), (1180591620717184811008, 1180591620717193199616), (1180591620717193199616, 1180591620717201588224), (1180591620717201588224, 1180591620717209976832), (1180591620717209976832, 1180591620717218365440), (1180591620717218365440, 1180591620717226754048), (1180591620717226754048, 1180591620717235142656), (1180591620717235142656, 1180591620717243531264), (1180591620717243531264, 1180591620717251919872), (1180591620717251919872, 1180591620717260308480), (1180591620717260308480, 1180591620717264502784), (1180591620717264502784, 1180591620717268697088), (1180591620717268697088, 1180591620717272891392), (1180591620717272891392, 1180591620717277085696), (1180591620717277085696, 1180591620717281280000), (1180591620717281280000, 1180591620717285474304), (1180591620717285474304, 1180591620717289668608), (1180591620717289668608, 1180591620717293862912), (1180591620717293862912, 1180591620717298057216), (1180591620717298057216, 1180591620717302251520), (1180591620717302251520, 1180591620717306445824), (1180591620717306445824, 1180591620717310640128), (1180591620717310640128, 1180591620717314834432), (1180591620717314834432, 1180591620717319028736), (1180591620717319028736, 1180591620717323223040), (1180591620717323223040, 1180591620717327417344), (1180591620717327417344, 1180591620717331611648), (1180591620717331611648, 1180591620717335805952), (1180591620717335805952, 1180591620717337903104), (1180591620717337903104, 1180591620717340000256), (1180591620717340000256, 1180591620717342097408), (1180591620717342097408, 1180591620717344194560), (1180591620717344194560, 1180591620717346291712), (1180591620717346291712, 1180591620717348388864), (1180591620717348388864, 1180591620717350486016), (1180591620717350486016, 1180591620717352583168), (1180591620717352583168, 1180591620717354680320), (1180591620717354680320, 1180591620717356777472), (1180591620717356777472, 1180591620717358874624), (1180591620717358874624, 1180591620717360971776), (1180591620717360971776, 1180591620717363068928), (1180591620717363068928, 1180591620717365166080), (1180591620717365166080, 1180591620717367263232), (1180591620717367263232, 1180591620717369360384), (1180591620717369360384, 1180591620717371457536), (1180591620717371457536, 1180591620717373554688), (1180591620717373554688, 1180591620717375651840), (1180591620717375651840, 1180591620717377748992), (1180591620717377748992, 1180591620717379846144), (1180591620717379846144, 1180591620717381943296), (1180591620717381943296, 1180591620717384040448), (1180591620717384040448, 1180591620717386137600), (1180591620717386137600, 1180591620717388234752), (1180591620717388234752, 1180591620717390331904), (1180591620717390331904, 1180591620717392429056), (1180591620717392429056, 1180591620717394526208), (1180591620717394526208, 1180591620717396623360), (1180591620717396623360, 1180591620717398720512), (1180591620717398720512, 1180591620717400817664), (1180591620717400817664, 1180591620717402914816), (1180591620717402914816, 1180591620717405011968), (1180591620717405011968, 1180591620717407109120), (1180591620717407109120, 1180591620717409206272), (1180591620717409206272, 1180591620717411303424), (1180591620717411303424, 1180591620717413400576), (1180591620717413400576, 1180591620717415497728), (1180591620717415497728, 1180591620717417594880), (1180591620717417594880, 1180591620717419692032), (1180591620717419692032, 1180591620717421789184), (1180591620717421789184, 1180591620717422837760), (1180591620717422837760, 1180591620717423886336), (1180591620717423886336, 1180591620717424934912), (1180591620717424934912, 1180591620717425983488), (1180591620717425983488, 1180591620717427032064), (1180591620717427032064, 1180591620717428080640), (1180591620717428080640, 1180591620717429129216), (1180591620717429129216, 1180591620717430177792), (1180591620717430177792, 1180591620717431226368), (1180591620717431226368, 1180591620717432274944), (1180591620717432274944, 1180591620717433323520), (1180591620717433323520, 1180591620717434372096), (1180591620717434372096, 1180591620717435420672), (1180591620717435420672, 1180591620717436469248), (1180591620717436469248, 1180591620717437517824), (1180591620717437517824, 1180591620717438566400), (1180591620717438566400, 1180591620717439614976), (1180591620717439614976, 1180591620717440663552), (1180591620717440663552, 1180591620717441712128), (1180591620717441712128, 1180591620717442760704), (1180591620717442760704, 1180591620717443809280), (1180591620717443809280, 1180591620717444857856), (1180591620717444857856, 1180591620717445906432), (1180591620717445906432, 1180591620717446955008), (1180591620717446955008, 1180591620717448003584), (1180591620717448003584, 1180591620717449052160), (1180591620717449052160, 1180591620717450100736), (1180591620717450100736, 1180591620717451149312), (1180591620717451149312, 1180591620717452197888), (1180591620717452197888, 1180591620717453246464), (1180591620717453246464, 1180591620717454295040), (1180591620717454295040, 1180591620717455343616), (1180591620717455343616, 1180591620717456392192), (1180591620717456392192, 1180591620717457440768), (1180591620717457440768, 1180591620717458489344), (1180591620717458489344, 1180591620717459537920), (1180591620717459537920, 1180591620717460586496), (1180591620717460586496, 1180591620717461635072), (1180591620717461635072, 1180591620717462683648), (1180591620717462683648, 1180591620717463732224), (1180591620717463732224, 1180591620717464780800), (1180591620717464780800, 1180591620717465829376), (1180591620717465829376, 1180591620717466877952), (1180591620717466877952, 1180591620717467926528), (1180591620717467926528, 1180591620717468975104), (1180591620717468975104, 1180591620717470023680), (1180591620717470023680, 1180591620717471072256), (1180591620717471072256, 1180591620717472120832), (1180591620717472120832, 1180591620717473169408), (1180591620717473169408, 1180591620717474217984), (1180591620717474217984, 1180591620717475266560), (1180591620717475266560, 1180591620717476315136), (1180591620717476315136, 1180591620717477363712), (1180591620717477363712, 1180591620717478412288), (1180591620717478412288, 1180591620717479460864), (1180591620717479460864, 1180591620717480509440), (1180591620717480509440, 1180591620717481558016), (1180591620717481558016, 1180591620717482606592), (1180591620717482606592, 1180591620717483655168), (1180591620717483655168, 1180591620717484703744), (1180591620717484703744, 1180591620717485752320), (1180591620717485752320, 1180591620717486800896), (1180591620717486800896, 1180591620717487849472), (1180591620717487849472, 1180591620717488898048), (1180591620717488898048, 1180591620717489946624), (1180591620717489946624, 1180591620717490995200), (1180591620717490995200, 1180591620717492043776), (1180591620717492043776, 1180591620717493092352), (1180591620717493092352, 1180591620717494140928), (1180591620717494140928, 1180591620717495189504), (1180591620717495189504, 1180591620717496238080), (1180591620717496238080, 1180591620717497286656), (1180591620717497286656, 1180591620717498335232), (1180591620717498335232, 1180591620717499383808), (1180591620717499383808, 1180591620717500432384), (1180591620717500432384, 1180591620717501480960), (1180591620717501480960, 1180591620717502529536), (1180591620717502529536, 1180591620717503578112), (1180591620717503578112, 1180591620717504626688), (1180591620717504626688, 1180591620717505675264), (1180591620717505675264, 1180591620717506723840), (1180591620717506723840, 1180591620717507772416), (1180591620717507772416, 1180591620717508820992), (1180591620717508820992, 1180591620717509869568), (1180591620717509869568, 1180591620717510918144), (1180591620717510918144, 1180591620717511966720), (1180591620717511966720, 1180591620717513015296), (1180591620717513015296, 1180591620717514063872), (1180591620717514063872, 1180591620717515112448), (1180591620717515112448, 1180591620717516161024), (1180591620717516161024, 1180591620717517209600), (1180591620717517209600, 1180591620717518258176), (1180591620717518258176, 1180591620717519306752), (1180591620717519306752, 1180591620717520355328), (1180591620717520355328, 1180591620717521403904), (1180591620717521403904, 1180591620717522452480), (1180591620717522452480, 1180591620717524549632), (1180591620717524549632, 1180591620717526646784), (1180591620717526646784, 1180591620717528743936), (1180591620717528743936, 1180591620717530841088), (1180591620717530841088, 1180591620717532938240), (1180591620717532938240, 1180591620717535035392), (1180591620717535035392, 1180591620717537132544), (1180591620717537132544, 1180591620717539229696), (1180591620717539229696, 1180591620717541326848), (1180591620717541326848, 1180591620717543424000), (1180591620717543424000, 1180591620717545521152), (1180591620717545521152, 1180591620717547618304), (1180591620717547618304, 1180591620717549715456), (1180591620717549715456, 1180591620717551812608), (1180591620717551812608, 1180591620717553909760), (1180591620717553909760, 1180591620717558104064), (1180591620717558104064, 1180591620717562298368), (1180591620717562298368, 1180591620717566492672), (1180591620717566492672, 1180591620717570686976), (1180591620717570686976, 1180591620717579075584), (1180591620717579075584, 1180591620717587464192), (1180591620717587464192, 1180591620717595852800), (1180591620717595852800, 1180591620717604241408), (1180591620717604241408, 1180591620717612630016)]
def reg2a1_tList : List Iv := [⟨1180591620717478412288, 1180591620717482606592⟩, ⟨1180591620717482606592, 1180591620717484703744⟩, ⟨1180591620717484703744, 1180591620717486800896⟩, ⟨1180591620717486800896, 1180591620717488898048⟩, ⟨1180591620717488898048, 1180591620717490995200⟩, ⟨1180591620717490995200, 1180591620717493092352⟩, ⟨1180591620717493092352, 1180591620717495189504⟩, ⟨1180591620717495189504, 1180591620717497286656⟩, ⟨1180591620717497286656, 1180591620717499383808⟩, ⟨1180591620717499383808, 1180591620717501480960⟩, ⟨1180591620717501480960, 1180591620717503578112⟩, ⟨1180591620717503578112, 1180591620717505675264⟩, ⟨1180591620717505675264, 1180591620717507772416⟩, ⟨1180591620717507772416, 1180591620717509869568⟩, ⟨1180591620717509869568, 1180591620717511966720⟩, ⟨1180591620717482606592, 1180591620717486800896⟩, ⟨1180591620717486800896, 1180591620717490995200⟩, ⟨1180591620717478412288, 1180591620717486800896⟩, ⟨1180591620717490995200, 1180591620717495189504⟩, ⟨1180591620717495189504, 1180591620717499383808⟩, ⟨1180591620717499383808, 1180591620717503578112⟩, ⟨1180591620717486800896, 1180591620717495189504⟩, ⟨1180591620717503578112, 1180591620717507772416⟩, ⟨1180591620717507772416, 1180591620717511966720⟩, ⟨1180591620717495189504, 1180591620717503578112⟩, ⟨1180591620717478412288, 1180591620717495189504⟩, ⟨1180591620717503578112, 1180591620717511966720⟩, ⟨1180591620717511966720, 1180591620717514063872⟩, ⟨1180591620717514063872, 1180591620717516161024⟩, ⟨1180591620717516161024, 1180591620717520355328⟩, ⟨1180591620717520355328, 1180591620717524549632⟩, ⟨1180591620717524549632, 1180591620717528743936⟩, ⟨1180591620717528743936, 1180591620717537132544⟩, ⟨1180591620717537132544, 1180591620717545521152⟩, ⟨1180591620717511966720, 1180591620717516161024⟩, ⟨1180591620717528743936, 1180591620717532938240⟩, ⟨1180591620717532938240, 1180591620717537132544⟩, ⟨1180591620717516161024, 1180591620717518258176⟩, ⟨1180591620717518258176, 1180591620717520355328⟩, ⟨1180591620717520355328, 1180591620717522452480⟩, ⟨1180591620717522452480, 1180591620717524549632⟩, ⟨1180591620717537132544, 1180591620717541326848⟩, ⟨1180591620717541326848, 1180591620717545521152⟩]
def reg2a1_aList : List Iv := [⟨1180591620717478412288, 1180591620717479460864⟩, ⟨1180591620717479460864, 1180591620717480509440⟩, ⟨1180591620717480509440, 1180591620717481558016⟩, ⟨1180591620717481558016, 1180591620717482606592⟩, ⟨1180591620717482606592, 1180591620717483655168⟩, ⟨1180591620717483655168, 1180591620717484703744⟩, ⟨1180591620717484703744, 1180591620717485752320⟩, ⟨1180591620717485752320, 1180591620717486800896⟩, ⟨1180591620717486800896, 1180591620717487849472⟩, ⟨1180591620717487849472, 1180591620717488898048⟩, ⟨1180591620717488898048, 1180591620717489946624⟩, ⟨1180591620717489946624, 1180591620717490995200⟩, ⟨1180591620717490995200, 1180591620717492043776⟩, ⟨1180591620717492043776, 1180591620717493092352⟩, ⟨1180591620717493092352, 1180591620717494140928⟩, ⟨1180591620717494140928, 1180591620717495189504⟩, ⟨1180591620717495189504, 1180591620717496587605⟩, ⟨1180591620717496587605, 1180591620717497985707⟩, ⟨1180591620717497985707, 1180591620717499383808⟩, ⟨1180591620717499383808, 1180591620717500781909⟩, ⟨1180591620717500781909, 1180591620717502180011⟩, ⟨1180591620717502180011, 1180591620717503578112⟩]
def reg2a1_cList : List Iv := [⟨1180591620717478412288, 1180591620717486800896⟩, ⟨1180591620717486800896, 1180591620717495189504⟩, ⟨1180591620717495189504, 1180591620717503578112⟩]
def reg2a1_bands : List (Iv × List (Nat × Nat × List Nat)) := [(⟨1180591620717478412288, 1180591620717511966720⟩, [(0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]), (1, 0, [0, 15, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]), (2, 0, [0, 15, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]), (3, 0, [0, 15, 16, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]), (4, 0, [0, 15, 16, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]), (5, 0, [17, 16, 18, 7, 8, 9, 10, 11, 12, 13, 14]), (6, 0, [17, 16, 18, 7, 8, 9, 10, 11, 12, 13, 14]), (7, 0, [17, 16, 18, 19, 9, 10, 11, 12, 13, 14]), (8, 1, [17, 16, 18, 19, 20, 11, 12, 13, 14]), (9, 1, [17, 16, 18, 19, 20, 11, 12, 13, 14]), (10, 1, [17, 21, 19, 20, 22, 13, 14]), (11, 1, [17, 21, 19, 20, 22, 23]), (12, 1, [17, 21, 19, 20, 22, 23]), (13, 1, [17, 21, 19, 20, 22, 23]), (14, 1, [17, 21, 19, 20, 22, 23]), (15, 1, [17, 21, 24, 22, 23]), (16, 2, [17, 21, 19, 20, 22, 23]), (17, 2, [17, 21, 24, 22, 23]), (18, 2, [25, 24, 22, 23]), (19, 2, [25, 24, 22, 23]), (20, 2, [25, 24, 26]), (21, 2, [25, 24, 26])]), (⟨1180591620717511966720, 1180591620717545521152⟩, [(0, 0, [27, 28, 29, 30, 31, 32, 33]), (1, 0, [27, 28, 29, 30, 31, 32, 33]), (2, 0, [27, 28, 29, 30, 31, 32, 33]), (3, 0, [27, 28, 29, 30, 31, 32, 33]), (4, 0, [27, 28, 29, 30, 31, 32, 33]), (5, 0, [27, 28, 29, 30, 31, 32, 33]), (6, 0, [27, 28, 29, 30, 31, 32, 33]), (7, 0, [27, 28, 29, 30, 31, 32, 33]), (8, 1, [27, 28, 29, 30, 31, 32, 33]), (9, 1, [27, 28, 29, 30, 31, 32, 33]), (10, 1, [34, 29, 30, 31, 32, 33]), (11, 1, [34, 29, 30, 31, 35, 36, 33]), (12, 1, [34, 29, 30, 31, 35, 36, 33]), (13, 1, [34, 29, 30, 31, 35, 36, 33]), (14, 1, [34, 29, 30, 31, 35, 36, 33]), (15, 1, [34, 29, 30, 31, 35, 36, 33]), (16, 2, [27, 28, 37, 38, 39, 40, 31, 35, 36, 33]), (17, 2, [34, 29, 30, 31, 35, 36, 33]), (18, 2, [34, 29, 30, 31, 35, 36, 33]), (19, 2, [34, 29, 30, 31, 35, 36, 41, 42]), (20, 2, [34, 29, 30, 31, 35, 36, 41, 42]), (21, 2, [34, 29, 30, 31, 35, 36, 41, 42])])]
theorem reg2a1_ok : checkRegion 1180591620716840878080 1180591620717612630016 1180591620717478412288 1180591620717545521152 1180591620717478412288 1180591620717503578112 reg2a1_segs reg2a1_tList reg2a1_aList reg2a1_cList reg2a1_bands = true := by decide +kernel

def reg2a2_segs : List (Nat × Nat) := [(1180591620716840878080, 1180591620716874432512), (1180591620716874432512, 1180591620716907986944), (1180591620716907986944, 1180591620716941541376), (1180591620716941541376, 1180591620716975095808), (1180591620716975095808, 1180591620717008650240), (1180591620717008650240, 1180591620717042204672), (1180591620717042204672, 1180591620717058981888), (1180591620717058981888, 1180591620717075759104), (1180591620717075759104, 1180591620717092536320), (1180591620717092536320, 1180591620717109313536), (1180591620717109313536, 1180591620717126090752), (1180591620717126090752, 1180591620717142867968), (1180591620717142867968, 1180591620717159645184), (1180591620717159645184, 1180591620717176422400), (1180591620717176422400, 1180591620717184811008), (1180591620717184811008, 1180591620717193199616), (1180591620717193199616, 1180591620717201588224), (1180591620717201588224, 1180591620717209976832), (1180591620717209976832, 1180591620717218365440), (1180591620717218365440, 1180591620717226754048), (1180591620717226754048, 1180591620717235142656), (1180591620717235142656, 1180591620717243531264), (1180591620717243531264, 1180591620717251919872), (1180591620717251919872, 1180591620717260308480), (1180591620717260308480, 1180591620717264502784), (1180591620717264502784, 1180591620717268697088), (1180591620717268697088, 1180591620717272891392), (1180591620717272891392, 1180591620717277085696), (1180591620717277085696, 1180591620717281280000), (1180591620717281280000, 1180591620717285474304), (1180591620717285474304, 1180591620717289668608), (1180591620717289668608, 1180591620717293862912), (1180591620717293862912, 1180591620717298057216), (1180591620717298057216, 1180591620717302251520), (1180591620717302251520, 1180591620717306445824), (1180591620717306445824, 1180591620717310640128), (1180591620717310640128, 1180591620717314834432), (1180591620717314834432, 1180591620717319028736), (1180591620717319028736, 1180591620717323223040), (1180591620717323223040, 1180591620717327417344), (1180591620717327417344, 1180591620717331611648), (1180591620717331611648, 1180591620717335805952), (1180591620717335805952, 1180591620717337903104), (1180591620717337903104, 1180591620717340000256), (1180591620717340000256, 1180591620717342097408), (1180591620717342097408, 1180591620717344194560), (1180591620717344194560, 1180591620717346291712), (1180591620717346291712, 1180591620717348388864), (1180591620717348388864, 1180591620717350486016), (1180591620717350486016, 1180591620717352583168), (1180591620717352583168, 1180591620717354680320), (1180591620717354680320, 1180591620717356777472), (1180591620717356777472, 1180591620717358874624), (1180591620717358874624, 1180591620717360971776), (1180591620717360971776, 1180591620717363068928), (1180591620717363068928, 1180591620717365166080), (1180591620717365166080, 1180591620717367263232), (1180591620717367263232, 1180591620717369360384), (1180591620717369360384, 1180591620717371457536), (1180591620717371457536, 1180591620717373554688), (1180591620717373554688, 1180591620717375651840), (1180591620717375651840, 1180591620717377748992), (1180591620717377748992, 1180591620717379846144), (1180591620717379846144, 1180591620717381943296), (1180591620717381943296, 1180591620717384040448), (1180591620717384040448, 1180591620717386137600), (1180591620717386137600, 1180591620717388234752), (1180591620717388234752, 1180591620717390331904), (1180591620717390331904, 1180591620717392429056), (1180591620717392429056, 1180591620717394526208), (1180591620717394526208, 1180591620717396623360), (1180591620717396623360, 1180591620717398720512), (1180591620717398720512, 1180591620717400817664), (1180591620717400817664, 1180591620717402914816), (1180591620717402914816, 1180591620717405011968), (1180591620717405011968, 1180591620717407109120), (1180591620717407109120, 1180591620717409206272), (1180591620717409206272, 1180591620717411303424), (1180591620717411303424, 1180591620717413400576), (1180591620717413400576, 1180591620717415497728), (1180591620717415497728, 1180591620717417594880), (1180591620717417594880, 1180591620717419692032), (1180591620717419692032, 1180591620717421789184), (1180591620717421789184, 1180591620717422837760), (1180591620717422837760, 1180591620717423886336), (1180591620717423886336, 1180591620717424934912), (1180591620717424934912, 1180591620717425983488), (1180591620717425983488, 1180591620717427032064), (1180591620717427032064, 1180591620717428080640), (1180591620717428080640, 1180591620717429129216), (1180591620717429129216, 1180591620717430177792), (1180591620717430177792, 1180591620717431226368), (1180591620717431226368, 1180591620717432274944), (1180591620717432274944, 1180591620717433323520), (1180591620717433323520, 1180591620717434372096), (1180591620717434372096, 1180591620717435420672), (1180591620717435420672, 1180591620717436469248), (1180591620717436469248, 1180591620717437517824), (1180591620717437517824, 1180591620717438566400), (1180591620717438566400, 1180591620717439614976), (1180591620717439614976, 1180591620717440663552), (1180591620717440663552, 1180591620717441712128), (1180591620717441712128, 1180591620717442760704), (1180591620717442760704, 1180591620717443809280), (1180591620717443809280, 1180591620717444857856), (1180591620717444857856, 1180591620717445906432), (1180591620717445906432, 1180591620717446955008), (1180591620717446955008, 1180591620717448003584), (1180591620717448003584, 1180591620717449052160), (1180591620717449052160, 1180591620717450100736), (1180591620717450100736, 1180591620717451149312), (1180591620717451149312, 1180591620717452197888), (1180591620717452197888, 1180591620717453246464), (1180591620717453246464, 1180591620717454295040), (1180591620717454295040, 1180591620717455343616), (1180591620717455343616, 1180591620717456392192), (1180591620717456392192, 1180591620717457440768), (1180591620717457440768, 1180591620717458489344), (1180591620717458489344, 1180591620717459537920), (1180591620717459537920, 1180591620717460586496), (1180591620717460586496, 1180591620717461635072), (1180591620717461635072, 1180591620717462683648), (1180591620717462683648, 1180591620717463732224), (1180591620717463732224, 1180591620717464780800), (1180591620717464780800, 1180591620717465829376), (1180591620717465829376, 1180591620717466877952), (1180591620717466877952, 1180591620717467926528), (1180591620717467926528, 1180591620717468975104), (1180591620717468975104, 1180591620717470023680), (1180591620717470023680, 1180591620717471072256), (1180591620717471072256, 1180591620717472120832), (1180591620717472120832, 1180591620717473169408), (1180591620717473169408, 1180591620717474217984), (1180591620717474217984, 1180591620717475266560), (1180591620717475266560, 1180591620717476315136), (1180591620717476315136, 1180591620717477363712), (1180591620717477363712, 1180591620717478412288), (1180591620717478412288, 1180591620717479460864), (1180591620717479460864, 1180591620717480509440), (1180591620717480509440, 1180591620717481558016), (1180591620717481558016, 1180591620717482606592), (1180591620717482606592, 1180591620717483655168), (1180591620717483655168, 1180591620717484703744), (1180591620717484703744, 1180591620717485752320), (1180591620717485752320, 1180591620717486800896), (1180591620717486800896, 1180591620717487849472), (1180591620717487849472, 1180591620717488898048), (1180591620717488898048, 1180591620717489946624), (1180591620717489946624, 1180591620717490995200), (1180591620717490995200, 1180591620717492043776), (1180591620717492043776, 1180591620717493092352), (1180591620717493092352, 1180591620717494140928), (1180591620717494140928, 1180591620717495189504), (1180591620717495189504, 1180591620717496238080), (1180591620717496238080, 1180591620717497286656), (1180591620717497286656, 1180591620717498335232), (1180591620717498335232, 1180591620717499383808), (1180591620717499383808, 1180591620717500432384), (1180591620717500432384, 1180591620717501480960), (1180591620717501480960, 1180591620717502529536), (1180591620717502529536, 1180591620717503578112), (1180591620717503578112, 1180591620717504626688), (1180591620717504626688, 1180591620717505675264), (1180591620717505675264, 1180591620717506723840), (1180591620717506723840, 1180591620717507772416), (1180591620717507772416, 1180591620717508820992), (1180591620717508820992, 1180591620717509869568), (1180591620717509869568, 1180591620717510918144), (1180591620717510918144, 1180591620717511966720), (1180591620717511966720, 1180591620717513015296), (1180591620717513015296, 1180591620717514063872), (1180591620717514063872, 1180591620717515112448), (1180591620717515112448, 1180591620717516161024), (1180591620717516161024, 1180591620717517209600), (1180591620717517209600, 1180591620717518258176), (1180591620717518258176, 1180591620717519306752), (1180591620717519306752, 1180591620717520355328), (1180591620717520355328, 1180591620717521403904), (1180591620717521403904, 1180591620717522452480), (1180591620717522452480, 1180591620717524549632), (1180591620717524549632, 1180591620717526646784), (1180591620717526646784, 1180591620717528743936), (1180591620717528743936, 1180591620717530841088), (1180591620717530841088, 1180591620717532938240), (1180591620717532938240, 1180591620717535035392), (1180591620717535035392, 1180591620717537132544), (1180591620717537132544, 1180591620717539229696), (1180591620717539229696, 1180591620717541326848), (1180591620717541326848, 1180591620717543424000), (1180591620717543424000, 1180591620717545521152), (1180591620717545521152, 1180591620717547618304), (1180591620717547618304, 1180591620717549715456), (1180591620717549715456, 1180591620717551812608), (1180591620717551812608, 1180591620717553909760), (1180591620717553909760, 1180591620717558104064), (1180591620717558104064, 1180591620717562298368), (1180591620717562298368, 1180591620717566492672), (1180591620717566492672, 1180591620717570686976), (1180591620717570686976, 1180591620717579075584), (1180591620717579075584, 1180591620717587464192), (1180591620717587464192, 1180591620717595852800), (1180591620717595852800, 1180591620717604241408), (1180591620717604241408, 1180591620717612630016)]
def reg2a2_tList : List Iv := [⟨1180591620717478412288, 1180591620717495189504⟩, ⟨1180591620717495189504, 1180591620717503578112⟩, ⟨1180591620717503578112, 1180591620717511966720⟩, ⟨1180591620717495189504, 1180591620717511966720⟩, ⟨1180591620717511966720, 1180591620717516161024⟩, ⟨1180591620717516161024, 1180591620717520355328⟩, ⟨1180591620717520355328, 1180591620717524549632⟩, ⟨1180591620717524549632, 1180591620717528743936⟩, ⟨1180591620717528743936, 1180591620717532938240⟩, ⟨1180591620717532938240, 1180591620717537132544⟩, ⟨1180591620717537132544, 1180591620717541326848⟩, ⟨1180591620717541326848, 1180591620717545521152⟩, ⟨1180591620717511966720, 1180591620717520355328⟩, ⟨1180591620717520355328, 1180591620717528743936⟩, ⟨1180591620717532938240, 1180591620717535035392⟩, ⟨1180591620717535035392, 1180591620717537132544⟩, ⟨1180591620717537132544, 1180591620717539229696⟩, ⟨1180591620717539229696, 1180591620717541326848⟩, ⟨1180591620717528743936, 1180591620717537132544⟩, ⟨1180591620717511966720, 1180591620717528743936⟩, ⟨1180591620717537132544, 1180591620717545521152⟩]
def reg2a2_aList : List Iv := [⟨1180591620717503578112, 1180591620717504976213⟩, ⟨1180591620717504976213, 1180591620717506374315⟩, ⟨1180591620717506374315, 1180591620717507772416⟩, ⟨1180591620717507772416, 1180591620717509170517⟩, ⟨1180591620717509170517, 1180591620717510568619⟩, ⟨1180591620717510568619, 1180591620717511966720⟩, ⟨1180591620717511966720, 1180591620717514063872⟩, ⟨1180591620717514063872, 1180591620717516161024⟩, ⟨1180591620717516161024, 1180591620717518258176⟩, ⟨1180591620717518258176, 1180591620717520355328⟩, ⟨1180591620717520355328, 1180591620717522452480⟩, ⟨1180591620717522452480, 1180591620717524549632⟩, ⟨1180591620717524549632, 1180591620717526646784⟩, ⟨1180591620717526646784, 1180591620717528743936⟩, ⟨1180591620717528743936, 1180591620717530841088⟩, ⟨1180591620717530841088, 1180591620717532938240⟩, ⟨1180591620717532938240, 1180591620717535035392⟩, ⟨1180591620717535035392, 1180591620717537132544⟩, ⟨1180591620717537132544, 1180591620717539229696⟩, ⟨1180591620717539229696, 1180591620717541326848⟩, ⟨1180591620717541326848, 1180591620717543424000⟩, ⟨1180591620717543424000, 1180591620717545521152⟩]
def reg2a2_cList : List Iv := [⟨1180591620717503578112, 1180591620717511966720⟩, ⟨1180591620717511966720, 1180591620717528743936⟩, ⟨1180591620717528743936, 1180591620717545521152⟩]
def reg2a2_bands : List (Iv × List (Nat × Nat × List Nat)) := [(⟨1180591620717478412288, 1180591620717511966720⟩, [(0, 0, [0, 1, 2]), (1, 0, [0, 1, 2]), (2, 0, [0, 1, 2]), (3, 0, [0, 1, 2]), (4, 0, [0, 3]), (5, 0, [0, 3]), (6, 1, [0, 1, 2]), (7, 1, [0, 3]), (8, 1, [0, 3]), (9, 1, [0, 3]), (10, 1, [0, 3]), (11, 1, [0, 3]), (12, 1, [0, 3]), (13, 1, [0, 3]), (14, 2, [0, 3]), (15, 2, [0, 3]), (16, 2, [0, 3]), (17, 2, [0, 3]), (18, 2, [0, 3]), (19, 2, [0, 3]), (20, 2, [0, 3]), (21, 2, [0, 3])]), (⟨1180591620717511966720, 1180591620717545521152⟩, [(0, 0, [4, 5, 6, 7, 8, 9, 10, 11]), (1, 0, [4, 5, 6, 7, 8, 9, 10, 11]), (2, 0, [12, 6, 7, 8, 9, 10, 11]), (3, 0, [12, 6, 7, 8, 9, 10, 11]), (4, 0, [12, 6, 7, 8, 9, 10, 11]), (5, 0, [12, 13, 8, 9, 10, 11]), (6, 1, [12, 6, 7, 8, 14, 15, 16, 17, 11]), (7, 1, [12, 6, 7, 8, 9, 10, 11]), (8, 1, [12, 6, 7, 8, 9, 10, 11]), (9, 1, [12, 13, 8, 9, 10, 11]), (10, 1, [12, 13, 8, 9, 10, 11]), (11, 1, [12, 13, 8, 9, 10, 11]), (12, 1, [12, 13, 18, 10, 11]), (13, 1, [12, 13, 18, 10, 11]), (14, 2, [12, 13, 18, 10, 11]), (15, 2, [12, 13, 18, 10, 11]), (16, 2, [19, 18, 20]), (17, 2, [19, 18, 20]), (18, 2, [19, 18, 20]), (19, 2, [19, 18, 20]), (20, 2, [19, 18, 20]), (21, 2, [19, 18, 20])])]
theorem reg2a2_ok : checkRegion 1180591620716840878080 1180591620717612630016 1180591620717478412288 1180591620717545521152 1180591620717503578112 1180591620717545521152 reg2a2_segs reg2a2_tList reg2a2_aList reg2a2_cList reg2a2_bands = true := by decide +kernel

def reg2b_segs : List (Nat × Nat) := [(1180591620716874432512, 1180591620716907986944), (1180591620716907986944, 1180591620716941541376), (1180591620716941541376, 1180591620716975095808), (1180591620716975095808, 1180591620717008650240), (1180591620717008650240, 1180591620717042204672), (1180591620717042204672, 1180591620717075759104), (1180591620717075759104, 1180591620717092536320), (1180591620717092536320, 1180591620717109313536), (1180591620717109313536, 1180591620717126090752), (1180591620717126090752, 1180591620717142867968), (1180591620717142867968, 1180591620717159645184), (1180591620717159645184, 1180591620717176422400), (1180591620717176422400, 1180591620717193199616), (1180591620717193199616, 1180591620717201588224), (1180591620717201588224, 1180591620717209976832), (1180591620717209976832, 1180591620717218365440), (1180591620717218365440, 1180591620717226754048), (1180591620717226754048, 1180591620717235142656), (1180591620717235142656, 1180591620717243531264), (1180591620717243531264, 1180591620717251919872), (1180591620717251919872, 1180591620717260308480), (1180591620717260308480, 1180591620717268697088), (1180591620717268697088, 1180591620717277085696), (1180591620717277085696, 1180591620717281280000), (1180591620717281280000, 1180591620717285474304), (1180591620717285474304, 1180591620717289668608), (1180591620717289668608, 1180591620717293862912), (1180591620717293862912, 1180591620717298057216), (1180591620717298057216, 1180591620717302251520), (1180591620717302251520, 1180591620717306445824), (1180591620717306445824, 1180591620717310640128), (1180591620717310640128, 1180591620717314834432), (1180591620717314834432, 1180591620717319028736), (1180591620717319028736, 1180591620717323223040), (1180591620717323223040, 1180591620717327417344), (1180591620717327417344, 1180591620717331611648), (1180591620717331611648, 1180591620717335805952), (1180591620717335805952, 1180591620717340000256), (1180591620717340000256, 1180591620717344194560), (1180591620717344194560, 1180591620717348388864), (1180591620717348388864, 1180591620717352583168), (1180591620717352583168, 1180591620717356777472), (1180591620717356777472, 1180591620717358874624), (1180591620717358874624, 1180591620717360971776), (1180591620717360971776, 1180591620717363068928), (1180591620717363068928, 1180591620717365166080), (1180591620717365166080, 1180591620717367263232), (1180591620717367263232, 1180591620717369360384), (1180591620717369360384, 1180591620717371457536), (1180591620717371457536, 1180591620717373554688), (1180591620717373554688, 1180591620717375651840), (1180591620717375651840, 1180591620717377748992), (1180591620717377748992, 1180591620717379846144), (1180591620717379846144, 1180591620717381943296), (1180591620717381943296, 1180591620717384040448), (1180591620717384040448, 1180591620717386137600), (1180591620717386137600, 1180591620717388234752), (1180591620717388234752, 1180591620717390331904), (1180591620717390331904, 1180591620717392429056), (1180591620717392429056, 1180591620717394526208), (1180591620717394526208, 1180591620717396623360), (1180591620717396623360, 1180591620717398720512), (1180591620717398720512, 1180591620717400817664), (1180591620717400817664, 1180591620717402914816), (1180591620717402914816, 1180591620717405011968), (1180591620717405011968, 1180591620717407109120), (1180591620717407109120, 1180591620717409206272), (1180591620717409206272, 1180591620717411303424), (1180591620717411303424, 1180591620717413400576), (1180591620717413400576, 1180591620717415497728), (1180591620717415497728, 1180591620717417594880), (1180591620717417594880, 1180591620717419692032), (1180591620717419692032, 1180591620717421789184), (1180591620717421789184, 1180591620717423886336), (1180591620717423886336, 1180591620717425983488), (1180591620717425983488, 1180591620717428080640), (1180591620717428080640, 1180591620717430177792), (1180591620717430177792, 1180591620717432274944), (1180591620717432274944, 1180591620717434372096), (1180591620717434372096, 1180591620717436469248), (1180591620717436469248, 1180591620717438566400), (1180591620717438566400, 1180591620717440663552), (1180591620717440663552, 1180591620717442760704), (1180591620717442760704, 1180591620717444857856), (1180591620717444857856, 1180591620717446955008), (1180591620717446955008, 1180591620717449052160), (1180591620717449052160, 1180591620717451149312), (1180591620717451149312, 1180591620717452197888), (1180591620717452197888, 1180591620717453246464), (1180591620717453246464, 1180591620717454295040), (1180591620717454295040, 1180591620717455343616), (1180591620717455343616, 1180591620717456392192), (1180591620717456392192, 1180591620717457440768), (1180591620717457440768, 1180591620717458489344), (1180591620717458489344, 1180591620717459537920), (1180591620717459537920, 1180591620717460586496), (1180591620717460586496, 1180591620717461635072), (1180591620717461635072, 1180591620717462683648), (1180591620717462683648, 1180591620717463732224), (1180591620717463732224, 1180591620717464780800), (1180591620717464780800, 1180591620717465829376), (1180591620717465829376, 1180591620717466877952), (1180591620717466877952, 1180591620717467926528), (1180591620717467926528, 1180591620717468975104), (1180591620717468975104, 1180591620717470023680), (1180591620717470023680, 1180591620717471072256), (1180591620717471072256, 1180591620717472120832), (1180591620717472120832, 1180591620717473169408), (1180591620717473169408, 1180591620717474217984), (1180591620717474217984, 1180591620717475266560), (1180591620717475266560, 1180591620717476315136), (1180591620717476315136, 1180591620717477363712), (1180591620717477363712, 1180591620717478412288), (1180591620717478412288, 1180591620717479460864), (1180591620717479460864, 1180591620717480509440), (1180591620717480509440, 1180591620717481558016), (1180591620717481558016, 1180591620717482606592), (1180591620717482606592, 1180591620717483655168), (1180591620717483655168, 1180591620717484703744), (1180591620717484703744, 1180591620717485752320), (1180591620717485752320, 1180591620717486800896), (1180591620717486800896, 1180591620717488898048), (1180591620717488898048, 1180591620717490995200), (1180591620717490995200, 1180591620717493092352), (1180591620717493092352, 1180591620717495189504), (1180591620717495189504, 1180591620717497286656), (1180591620717497286656, 1180591620717499383808), (1180591620717499383808, 1180591620717501480960), (1180591620717501480960, 1180591620717503578112), (1180591620717503578112, 1180591620717505675264), (1180591620717505675264, 1180591620717507772416), (1180591620717507772416, 1180591620717509869568), (1180591620717509869568, 1180591620717511966720), (1180591620717511966720, 1180591620717514063872), (1180591620717514063872, 1180591620717516161024), (1180591620717516161024, 1180591620717518258176), (1180591620717518258176, 1180591620717520355328), (1180591620717520355328, 1180591620717522452480), (1180591620717522452480, 1180591620717524549632), (1180591620717524549632, 1180591620717528743936), (1180591620717528743936, 1180591620717532938240), (1180591620717532938240, 1180591620717537132544), (1180591620717537132544, 1180591620717541326848), (1180591620717541326848, 1180591620717545521152), (1180591620717545521152, 1180591620717553909760), (1180591620717553909760, 1180591620717562298368), (1180591620717562298368, 1180591620717570686976), (1180591620717570686976, 1180591620717579075584), (1180591620717579075584, 1180591620717587464192)]
def reg2b_tList : List Iv := [⟨1180591620717545521152, 1180591620717553909760⟩, ⟨1180591620717553909760, 1180591620717562298368⟩, ⟨1180591620717562298368, 1180591620717579075584⟩, ⟨1180591620717545521152, 1180591620717549715456⟩, ⟨1180591620717549715456, 1180591620717553909760⟩, ⟨1180591620717562298368, 1180591620717570686976⟩, ⟨1180591620717570686976, 1180591620717579075584⟩, ⟨1180591620717553909760, 1180591620717558104064⟩, ⟨1180591620717558104064, 1180591620717562298368⟩, ⟨1180591620717562298368, 1180591620717566492672⟩, ⟨1180591620717566492672, 1180591620717570686976⟩, ⟨1180591620717570686976, 1180591620717574881280⟩, ⟨1180591620717574881280, 1180591620717579075584⟩, ⟨1180591620717579075584, 1180591620717595852800⟩, ⟨1180591620717595852800, 1180591620717612630016⟩, ⟨1180591620717579075584, 1180591620717612630016⟩, ⟨1180591620717579075584, 1180591620717587464192⟩, ⟨1180591620717587464192, 1180591620717595852800⟩]
def reg2b_aList : List Iv := [⟨1180591620717478412288, 1180591620717480509440⟩, ⟨1180591620717480509440, 1180591620717482606592⟩, ⟨1180591620717482606592, 1180591620717484703744⟩, ⟨1180591620717484703744, 1180591620717486800896⟩, ⟨1180591620717486800896, 1180591620717488898048⟩, ⟨1180591620717488898048, 1180591620717490995200⟩, ⟨1180591620717490995200, 1180591620717493092352⟩, ⟨1180591620717493092352, 1180591620717495189504⟩, ⟨1180591620717495189504, 1180591620717497286656⟩, ⟨1180591620717497286656, 1180591620717499383808⟩, ⟨1180591620717499383808, 1180591620717501480960⟩, ⟨1180591620717501480960, 1180591620717503578112⟩, ⟨1180591620717503578112, 1180591620717505675264⟩, ⟨1180591620717505675264, 1180591620717507772416⟩, ⟨1180591620717507772416, 1180591620717509869568⟩, ⟨1180591620717509869568, 1180591620717511966720⟩, ⟨1180591620717511966720, 1180591620717514063872⟩, ⟨1180591620717514063872, 1180591620717516161024⟩, ⟨1180591620717516161024, 1180591620717518258176⟩, ⟨1180591620717518258176, 1180591620717520355328⟩, ⟨1180591620717520355328, 1180591620717522452480⟩, ⟨1180591620717522452480, 1180591620717524549632⟩, ⟨1180591620717524549632, 1180591620717526646784⟩, ⟨1180591620717526646784, 1180591620717528743936⟩, ⟨1180591620717528743936, 1180591620717530841088⟩, ⟨1180591620717530841088, 1180591620717532938240⟩, ⟨1180591620717532938240, 1180591620717535035392⟩, ⟨1180591620717535035392, 1180591620717537132544⟩, ⟨1180591620717537132544, 1180591620717539229696⟩, ⟨1180591620717539229696, 1180591620717541326848⟩, ⟨1180591620717541326848, 1180591620717543424000⟩, ⟨1180591620717543424000, 1180591620717545521152⟩]
def reg2b_cList : List Iv := [⟨1180591620717478412288, 1180591620717495189504⟩, ⟨1180591620717495189504, 1180591620717511966720⟩, ⟨1180591620717511966720, 1180591620717528743936⟩, ⟨1180591620717528743936, 1180591620717545521152⟩]
def reg2b_bands : List (Iv × List (Nat × Nat × List Nat)) := [(⟨1180591620717545521152, 1180591620717579075584⟩, [(0, 0, [0, 1, 2]), (1, 0, [0, 1, 2]), (2, 0, [0, 1, 2]), (3, 0, [0, 1, 2]), (4, 0, [0, 1, 2]), (5, 0, [0, 1, 2]), (6, 0, [0, 1, 2]), (7, 0, [0, 1, 2]), (8, 1, [0, 1, 2]), (9, 1, [3, 4, 1, 2]), (10, 1, [3, 4, 1, 2]), (11, 1, [3, 4, 1, 2]), (12, 1, [3, 4, 1, 2]), (13, 1, [3, 4, 1, 2]), (14, 1, [3, 4, 1, 2]), (15, 1, [3, 4, 1, 5, 6]), (16, 2, [3, 4, 7, 8, 5, 6]), (17, 2, [3, 4, 7, 8, 5, 6]), (18, 2, [3, 4, 7, 8, 5, 6]), (19, 2, [3, 4, 7, 8, 5, 6]), (20, 2, [3, 4, 7, 8, 5, 6]), (21, 2, [3, 4, 7, 8, 5, 6]), (22, 2, [3, 4, 7, 8, 5, 6]), (23, 2, [3, 4, 7, 8, 5, 6]), (24, 3, [3, 4, 7, 8, 9, 10, 6]), (25, 3, [3, 4, 7, 8, 9, 10, 6]), (26, 3, [3, 4, 7, 8, 9, 10, 6]), (27, 3, [3, 4, 7, 8, 9, 10, 6]), (28, 3, [3, 4, 7, 8, 9, 10, 6]), (29, 3, [0, 7, 8, 9, 10, 6]), (30, 3, [0, 7, 8, 9, 10, 11, 12]), (31, 3, [0, 7, 8, 9, 10, 11, 12])]), (⟨1180591620717579075584, 1180591620717612630016⟩, [(0, 0, [13, 14]), (1, 0, [13, 14]), (2, 0, [13, 14]), (3, 0, [13, 14]), (4, 0, [13, 14]), (5, 0, [15]), (6, 0, [15]), (7, 0, [15]), (8, 1, [15]), (9, 1, [15]), (10, 1, [15]), (11, 1, [15]), (12, 1, [15]), (13, 1, [15]), (14, 1, [15]), (15, 1, [15]), (16, 2, [15]), (17, 2, [13, 14]), (18, 2, [13, 14]), (19, 2, [13, 14]), (20, 2, [13, 14]), (21, 2, [13, 14]), (22, 2, [13, 14]), (23, 2, [13, 14]), (24, 3, [13, 14]), (25, 3, [13, 14]), (26, 3, [16, 17, 14]), (27, 3, [16, 17, 14]), (28, 3, [16, 17, 14]), (29, 3, [16, 17, 14]), (30, 3, [16, 17, 14]), (31, 3, [16, 17, 14])])]
theorem reg2b_ok : checkRegion 1180591620716874432512 1180591620717587464192 1180591620717545521152 1180591620717612630016 1180591620717478412288 1180591620717545521152 reg2b_segs reg2b_tList reg2b_aList reg2b_cList reg2b_bands = true := by decide +kernel

def reg3_segs : List (Nat × Nat) := [(1180591620716874432512, 1180591620716907986944), (1180591620716907986944, 1180591620716941541376), (1180591620716941541376, 1180591620716975095808), (1180591620716975095808, 1180591620717008650240), (1180591620717008650240, 1180591620717042204672), (1180591620717042204672, 1180591620717075759104), (1180591620717075759104, 1180591620717109313536), (1180591620717109313536, 1180591620717126090752), (1180591620717126090752, 1180591620717142867968), (1180591620717142867968, 1180591620717159645184), (1180591620717159645184, 1180591620717176422400), (1180591620717176422400, 1180591620717193199616), (1180591620717193199616, 1180591620717209976832), (1180591620717209976832, 1180591620717226754048), (1180591620717226754048, 1180591620717235142656), (1180591620717235142656, 1180591620717243531264), (1180591620717243531264, 1180591620717251919872), (1180591620717251919872, 1180591620717260308480), (1180591620717260308480, 1180591620717268697088), (1180591620717268697088, 1180591620717277085696), (1180591620717277085696, 1180591620717285474304), (1180591620717285474304, 1180591620717293862912), (1180591620717293862912, 1180591620717298057216), (1180591620717298057216, 1180591620717302251520), (1180591620717302251520, 1180591620717306445824), (1180591620717306445824, 1180591620717310640128), (1180591620717310640128, 1180591620717314834432), (1180591620717314834432, 1180591620717319028736), (1180591620717319028736, 1180591620717323223040), (1180591620717323223040, 1180591620717327417344), (1180591620717327417344, 1180591620717331611648), (1180591620717331611648, 1180591620717335805952), (1180591620717335805952, 1180591620717340000256), (1180591620717340000256, 1180591620717344194560), (1180591620717344194560, 1180591620717348388864), (1180591620717348388864, 1180591620717352583168), (1180591620717352583168, 1180591620717356777472), (1180591620717356777472, 1180591620717360971776), (1180591620717360971776, 1180591620717365166080), (1180591620717365166080, 1180591620717367263232), (1180591620717367263232, 1180591620717369360384), (1180591620717369360384, 1180591620717371457536), (1180591620717371457536, 1180591620717373554688), (1180591620717373554688, 1180591620717375651840), (1180591620717375651840, 1180591620717377748992), (1180591620717377748992, 1180591620717379846144), (1180591620717379846144, 1180591620717381943296), (1180591620717381943296, 1180591620717384040448), (1180591620717384040448, 1180591620717386137600), (1180591620717386137600, 1180591620717388234752), (1180591620717388234752, 1180591620717390331904), (1180591620717390331904, 1180591620717392429056), (1180591620717392429056, 1180591620717394526208), (1180591620717394526208, 1180591620717396623360), (1180591620717396623360, 1180591620717398720512), (1180591620717398720512, 1180591620717400817664), (1180591620717400817664, 1180591620717402914816), (1180591620717402914816, 1180591620717405011968), (1180591620717405011968, 1180591620717407109120), (1180591620717407109120, 1180591620717409206272), (1180591620717409206272, 1180591620717411303424), (1180591620717411303424, 1180591620717413400576), (1180591620717413400576, 1180591620717415497728), (1180591620717415497728, 1180591620717417594880), (1180591620717417594880, 1180591620717419692032), (1180591620717419692032, 1180591620717421789184), (1180591620717421789184, 1180591620717423886336), (1180591620717423886336, 1180591620717425983488), (1180591620717425983488, 1180591620717428080640), (1180591620717428080640, 1180591620717430177792), (1180591620717430177792, 1180591620717432274944), (1180591620717432274944, 1180591620717434372096), (1180591620717434372096, 1180591620717436469248), (1180591620717436469248, 1180591620717438566400), (1180591620717438566400, 1180591620717440663552), (1180591620717440663552, 1180591620717442760704), (1180591620717442760704, 1180591620717444857856), (1180591620717444857856, 1180591620717446955008), (1180591620717446955008, 1180591620717448003584), (1180591620717448003584, 1180591620717449052160), (1180591620717449052160, 1180591620717450100736), (1180591620717450100736, 1180591620717451149312), (1180591620717451149312, 1180591620717452197888), (1180591620717452197888, 1180591620717453246464), (1180591620717453246464, 1180591620717454295040), (1180591620717454295040, 1180591620717455343616), (1180591620717455343616, 1180591620717456392192), (1180591620717456392192, 1180591620717457440768), (1180591620717457440768, 1180591620717458489344), (1180591620717458489344, 1180591620717459537920), (1180591620717459537920, 1180591620717460586496), (1180591620717460586496, 1180591620717461635072), (1180591620717461635072, 1180591620717462683648), (1180591620717462683648, 1180591620717463732224), (1180591620717463732224, 1180591620717464780800), (1180591620717464780800, 1180591620717465829376), (1180591620717465829376, 1180591620717466877952), (1180591620717466877952, 1180591620717467926528), (1180591620717467926528, 1180591620717468975104), (1180591620717468975104, 1180591620717470023680), (1180591620717470023680, 1180591620717471072256), (1180591620717471072256, 1180591620717472120832), (1180591620717472120832, 1180591620717474217984), (1180591620717474217984, 1180591620717476315136), (1180591620717476315136, 1180591620717478412288), (1180591620717478412288, 1180591620717480509440), (1180591620717480509440, 1180591620717482606592), (1180591620717482606592, 1180591620717484703744), (1180591620717484703744, 1180591620717486800896), (1180591620717486800896, 1180591620717488898048), (1180591620717488898048, 1180591620717490995200), (1180591620717490995200, 1180591620717493092352), (1180591620717493092352, 1180591620717495189504), (1180591620717495189504, 1180591620717497286656), (1180591620717497286656, 1180591620717499383808), (1180591620717499383808, 1180591620717501480960), (1180591620717501480960, 1180591620717503578112), (1180591620717503578112, 1180591620717507772416), (1180591620717507772416, 1180591620717511966720), (1180591620717511966720, 1180591620717516161024), (1180591620717516161024, 1180591620717520355328), (1180591620717520355328, 1180591620717528743936), (1180591620717528743936, 1180591620717537132544), (1180591620717537132544, 1180591620717545521152), (1180591620717545521152, 1180591620717553909760), (1180591620717553909760, 1180591620717562298368)]
def reg3_tList : List Iv := [⟨1180591620717612630016, 1180591620717629407232⟩, ⟨1180591620717629407232, 1180591620717646184448⟩, ⟨1180591620717646184448, 1180591620717679738880⟩, ⟨1180591620717612630016, 1180591620717646184448⟩, ⟨1180591620717679738880, 1180591620717713293312⟩, ⟨1180591620717713293312, 1180591620717746847744⟩, ⟨1180591620717679738880, 1180591620717746847744⟩, ⟨1180591620717746847744, 1180591620717780402176⟩, ⟨1180591620717780402176, 1180591620717813956608⟩, ⟨1180591620717746847744, 1180591620717813956608⟩]
def reg3_aList : List Iv := [⟨1180591620717478412288, 1180591620717482606592⟩, ⟨1180591620717482606592, 1180591620717486800896⟩, ⟨1180591620717486800896, 1180591620717490995200⟩, ⟨1180591620717490995200, 1180591620717495189504⟩, ⟨1180591620717495189504, 1180591620717499383808⟩, ⟨1180591620717499383808, 1180591620717503578112⟩, ⟨1180591620717503578112, 1180591620717507772416⟩, ⟨1180591620717507772416, 1180591620717511966720⟩, ⟨1180591620717511966720, 1180591620717516161024⟩, ⟨1180591620717516161024, 1180591620717520355328⟩, ⟨1180591620717520355328, 1180591620717524549632⟩, ⟨1180591620717524549632, 1180591620717528743936⟩, ⟨1180591620717528743936, 1180591620717532938240⟩, ⟨1180591620717532938240, 1180591620717537132544⟩, ⟨1180591620717537132544, 1180591620717541326848⟩, ⟨1180591620717541326848, 1180591620717545521152⟩]
def reg3_cList : List Iv := [⟨1180591620717478412288, 1180591620717495189504⟩, ⟨1180591620717495189504, 1180591620717511966720⟩, ⟨1180591620717511966720, 1180591620717528743936⟩, ⟨1180591620717528743936, 1180591620717545521152⟩]
def reg3_bands : List (Iv × List (Nat × Nat × List Nat)) := [(⟨1180591620717612630016, 1180591620717679738880⟩, [(0, 0, [0, 1, 2]), (1, 0, [0, 1, 2]), (2, 0, [3, 2]), (3, 0, [3, 2]), (4, 1, [3, 2]), (5, 1, [3, 2]), (6, 1, [3, 2]), (7, 1, [3, 2]), (8, 2, [3, 2]), (9, 2, [3, 2]), (10, 2, [3, 2]), (11, 2, [3, 2]), (12, 3, [3, 2]), (13, 3, [3, 2]), (14, 3, [0, 1, 2]), (15, 3, [0, 1, 2])]), (⟨1180591620717679738880, 1180591620717746847744⟩, [(0, 0, [4, 5]), (1, 0, [4, 5]), (2, 0, [4, 5]), (3, 0, [4, 5]), (4, 1, [4, 5]), (5, 1, [4, 5]), (6, 1, [6]), (7, 1, [6]), (8, 2, [6]), (9, 2, [6]), (10, 2, [6]), (11, 2, [6]), (12, 3, [6]), (13, 3, [6]), (14, 3, [6]), (15, 3, [6])]), (⟨1180591620717746847744, 1180591620717813956608⟩, [(0, 0, [7, 8]), (1, 0, [7, 8]), (2, 0, [7, 8]), (3, 0, [9]), (4, 1, [9]), (5, 1, [9]), (6, 1, [9]), (7, 1, [9]), (8, 2, [9]), (9, 2, [9]), (10, 2, [9]), (11, 2, [9]), (12, 3, [7, 8]), (13, 3, [7, 8]), (14, 3, [7, 8]), (15, 3, [7, 8])])]
theorem reg3_ok : checkRegion 1180591620716874432512 1180591620717562298368 1180591620717612630016 1180591620717813956608 1180591620717478412288 1180591620717545521152 reg3_segs reg3_tList reg3_aList reg3_cList reg3_bands = true := by decide +kernel

def reg4_segs : List (Nat × Nat) := [(1180591620716807323648, 1180591620716840878080), (1180591620716840878080, 1180591620716874432512), (1180591620716874432512, 1180591620716907986944), (1180591620716907986944, 1180591620716941541376), (1180591620716941541376, 1180591620716975095808), (1180591620716975095808, 1180591620717008650240), (1180591620717008650240, 1180591620717042204672), (1180591620717042204672, 1180591620717058981888), (1180591620717058981888, 1180591620717075759104), (1180591620717075759104, 1180591620717092536320), (1180591620717092536320, 1180591620717109313536), (1180591620717109313536, 1180591620717126090752), (1180591620717126090752, 1180591620717142867968), (1180591620717142867968, 1180591620717159645184), (1180591620717159645184, 1180591620717168033792), (1180591620717168033792, 1180591620717176422400), (1180591620717176422400, 1180591620717184811008), (1180591620717184811008, 1180591620717193199616), (1180591620717193199616, 1180591620717201588224), (1180591620717201588224, 1180591620717209976832), (1180591620717209976832, 1180591620717218365440), (1180591620717218365440, 1180591620717226754048), (1180591620717226754048, 1180591620717235142656), (1180591620717235142656, 1180591620717243531264), (1180591620717243531264, 1180591620717251919872), (1180591620717251919872, 1180591620717256114176), (1180591620717256114176, 1180591620717260308480), (1180591620717260308480, 1180591620717264502784), (1180591620717264502784, 1180591620717268697088), (1180591620717268697088, 1180591620717272891392), (1180591620717272891392, 1180591620717277085696), (1180591620717277085696, 1180591620717281280000), (1180591620717281280000, 1180591620717285474304), (1180591620717285474304, 1180591620717289668608), (1180591620717289668608, 1180591620717293862912), (1180591620717293862912, 1180591620717298057216), (1180591620717298057216, 1180591620717302251520), (1180591620717302251520, 1180591620717306445824), (1180591620717306445824, 1180591620717310640128), (1180591620717310640128, 1180591620717314834432), (1180591620717314834432, 1180591620717319028736), (1180591620717319028736, 1180591620717323223040), (1180591620717323223040, 1180591620717327417344), (1180591620717327417344, 1180591620717331611648), (1180591620717331611648, 1180591620717333708800), (1180591620717333708800, 1180591620717335805952), (1180591620717335805952, 1180591620717337903104), (1180591620717337903104, 1180591620717340000256), (1180591620717340000256, 1180591620717342097408), (1180591620717342097408, 1180591620717344194560), (1180591620717344194560, 1180591620717346291712), (1180591620717346291712, 1180591620717348388864), (1180591620717348388864, 1180591620717350486016), (1180591620717350486016, 1180591620717352583168), (1180591620717352583168, 1180591620717354680320), (1180591620717354680320, 1180591620717356777472), (1180591620717356777472, 1180591620717358874624), (1180591620717358874624, 1180591620717360971776), (1180591620717360971776, 1180591620717363068928), (1180591620717363068928, 1180591620717365166080), (1180591620717365166080, 1180591620717367263232), (1180591620717367263232, 1180591620717369360384), (1180591620717369360384, 1180591620717371457536), (1180591620717371457536, 1180591620717373554688), (1180591620717373554688, 1180591620717375651840), (1180591620717375651840, 1180591620717377748992), (1180591620717377748992, 1180591620717379846144), (1180591620717379846144, 1180591620717381943296), (1180591620717381943296, 1180591620717384040448), (1180591620717384040448, 1180591620717386137600), (1180591620717386137600, 1180591620717388234752), (1180591620717388234752, 1180591620717390331904), (1180591620717390331904, 1180591620717392429056), (1180591620717392429056, 1180591620717394526208), (1180591620717394526208, 1180591620717396623360), (1180591620717396623360, 1180591620717398720512), (1180591620717398720512, 1180591620717400817664), (1180591620717400817664, 1180591620717402914816), (1180591620717402914816, 1180591620717405011968), (1180591620717405011968, 1180591620717407109120), (1180591620717407109120, 1180591620717409206272), (1180591620717409206272, 1180591620717411303424), (1180591620717411303424, 1180591620717413400576), (1180591620717413400576, 1180591620717415497728), (1180591620717415497728, 1180591620717417594880), (1180591620717417594880, 1180591620717419692032), (1180591620717419692032, 1180591620717421789184), (1180591620717421789184, 1180591620717423886336), (1180591620717423886336, 1180591620717425983488), (1180591620717425983488, 1180591620717428080640), (1180591620717428080640, 1180591620717430177792), (1180591620717430177792, 1180591620717432274944), (1180591620717432274944, 1180591620717434372096), (1180591620717434372096, 1180591620717436469248), (1180591620717436469248, 1180591620717438566400), (1180591620717438566400, 1180591620717440663552), (1180591620717440663552, 1180591620717442760704), (1180591620717442760704, 1180591620717444857856), (1180591620717444857856, 1180591620717446955008), (1180591620717446955008, 1180591620717449052160), (1180591620717449052160, 1180591620717453246464), (1180591620717453246464, 1180591620717457440768), (1180591620717457440768, 1180591620717461635072), (1180591620717461635072, 1180591620717465829376), (1180591620717465829376, 1180591620717470023680), (1180591620717470023680, 1180591620717474217984), (1180591620717474217984, 1180591620717478412288), (1180591620717478412288, 1180591620717486800896), (1180591620717486800896, 1180591620717495189504), (1180591620717495189504, 1180591620717511966720)]
def reg4_tList : List Iv := [⟨1180591620717813956608, 1180591620717847511040⟩, ⟨1180591620717847511040, 1180591620717881065472⟩, ⟨1180591620717813956608, 1180591620717881065472⟩, ⟨1180591620717847511040, 1180591620717864288256⟩, ⟨1180591620717864288256, 1180591620717881065472⟩, ⟨1180591620717881065472, 1180591620717948174336⟩, ⟨1180591620717881065472, 1180591620717914619904⟩, ⟨1180591620717914619904, 1180591620717948174336⟩, ⟨1180591620717914619904, 1180591620717931397120⟩, ⟨1180591620717931397120, 1180591620717948174336⟩, ⟨1180591620717881065472, 1180591620717897842688⟩, ⟨1180591620717897842688, 1180591620717914619904⟩, ⟨1180591620717948174336, 1180591620718015283200⟩, ⟨1180591620717948174336, 1180591620717981728768⟩, ⟨1180591620717981728768, 1180591620718015283200⟩, ⟨1180591620717981728768, 1180591620717998505984⟩, ⟨1180591620717998505984, 1180591620718015283200⟩, ⟨1180591620717948174336, 1180591620717964951552⟩, ⟨1180591620717964951552, 1180591620717981728768⟩, ⟨1180591620717981728768, 1180591620717990117376⟩, ⟨1180591620717990117376, 1180591620717998505984⟩, ⟨1180591620717998505984, 1180591620718006894592⟩, ⟨1180591620718006894592, 1180591620718015283200⟩, ⟨1180591620718015283200, 1180591620718082392064⟩, ⟨1180591620718015283200, 1180591620718048837632⟩, ⟨1180591620718048837632, 1180591620718082392064⟩, ⟨1180591620718048837632, 1180591620718065614848⟩, ⟨1180591620718065614848, 1180591620718082392064⟩, ⟨1180591620718015283200, 1180591620718032060416⟩, ⟨1180591620718032060416, 1180591620718048837632⟩, ⟨1180591620718032060416, 1180591620718040449024⟩, ⟨1180591620718040449024, 1180591620718048837632⟩, ⟨1180591620718048837632, 1180591620718057226240⟩, ⟨1180591620718057226240, 1180591620718065614848⟩, ⟨1180591620718065614848, 1180591620718074003456⟩, ⟨1180591620718074003456, 1180591620718082392064⟩, ⟨1180591620718015283200, 1180591620718023671808⟩, ⟨1180591620718023671808, 1180591620718032060416⟩, ⟨1180591620718074003456, 1180591620718078197760⟩, ⟨1180591620718078197760, 1180591620718082392064⟩]
def reg4_aList : List Iv := [⟨1180591620717478412288, 1180591620717482606592⟩, ⟨1180591620717482606592, 1180591620717486800896⟩, ⟨1180591620717486800896, 1180591620717490995200⟩, ⟨1180591620717490995200, 1180591620717495189504⟩, ⟨1180591620717495189504, 1180591620717499383808⟩, ⟨1180591620717499383808, 1180591620717503578112⟩, ⟨1180591620717503578112, 1180591620717507772416⟩, ⟨1180591620717507772416, 1180591620717511966720⟩, ⟨1180591620717511966720, 1180591620717516161024⟩, ⟨1180591620717516161024, 1180591620717520355328⟩, ⟨1180591620717520355328, 1180591620717524549632⟩, ⟨1180591620717524549632, 1180591620717528743936⟩, ⟨1180591620717528743936, 1180591620717532938240⟩, ⟨1180591620717532938240, 1180591620717537132544⟩, ⟨1180591620717537132544, 1180591620717541326848⟩, ⟨1180591620717541326848, 1180591620717545521152⟩]
def reg4_cList : List Iv := [⟨1180591620717478412288, 1180591620717495189504⟩, ⟨1180591620717495189504, 1180591620717511966720⟩, ⟨1180591620717511966720, 1180591620717528743936⟩, ⟨1180591620717528743936, 1180591620717545521152⟩]
def reg4_bands : List (Iv × List (Nat × Nat × List Nat)) := [(⟨1180591620717813956608, 1180591620717881065472⟩, [(0, 0, [0, 1]), (1, 0, [2]), (2, 0, [2]), (3, 0, [2]), (4, 1, [2]), (5, 1, [2]), (6, 1, [2]), (7, 1, [2]), (8, 2, [0, 1]), (9, 2, [0, 1]), (10, 2, [0, 1]), (11, 2, [0, 1]), (12, 3, [0, 1]), (13, 3, [0, 1]), (14, 3, [0, 1]), (15, 3, [0, 3, 4])]), (⟨1180591620717881065472, 1180591620717948174336⟩, [(0, 0, [5]), (1, 0, [5]), (2, 0, [5]), (3, 0, [5]), (4, 1, [5]), (5, 1, [5]), (6, 1, [6, 7]), (7, 1, [6, 7]), (8, 2, [6, 7]), (9, 2, [6, 7]), (10, 2, [6, 7]), (11, 2, [6, 7]), (12, 3, [6, 7]), (13, 3, [6, 8, 9]), (14, 3, [10, 11, 8, 9]), (15, 3, [10, 11, 8, 9])]), (⟨1180591620717948174336, 1180591620718015283200⟩, [(0, 0, [12]), (1, 0, [12]), (2, 0, [12]), (3, 0, [12]), (4, 1, [12]), (5, 1, [13, 14]), (6, 1, [13, 14]), (7, 1, [13, 14]), (8, 2, [13, 14]), (9, 2, [13, 14]), (10, 2, [13, 14]), (11, 2, [13, 14]), (12, 3, [13, 15, 16]), (13, 3, [17, 18, 15, 16]), (14, 3, [17, 18, 15, 16]), (15, 3, [17, 18, 19, 20, 21, 22])]), (⟨1180591620718015283200, 1180591620718082392064⟩, [(0, 0, [23]), (1, 0, [23]), (2, 0, [23]), (3, 0, [24, 25]), (4, 1, [24, 25]), (5, 1, [24, 25]), (6, 1, [24, 25]), (7, 1, [24, 25]), (8, 2, [24, 25]), (9, 2, [24, 25]), (10, 2, [24, 26, 27]), (11, 2, [28, 29, 26, 27]), (12, 3, [28, 29, 26, 27]), (13, 3, [28, 29, 26, 27]), (14, 3, [28, 30, 31, 32, 33, 34, 35]), (15, 3, [36, 37, 30, 31, 32, 33, 34, 38, 39])])]
theorem reg4_ok : checkRegion 1180591620716807323648 1180591620717511966720 1180591620717813956608 1180591620718082392064 1180591620717478412288 1180591620717545521152 reg4_segs reg4_tList reg4_aList reg4_cList reg4_bands = true := by decide +kernel

private lemma toReal_eq_nat_div (n k : Nat) (h : n = B + k) : toReal n = (k : ℝ) / (S : ℝ) := by
  rw [h, toReal_B_add]

lemma H_nonneg (t : ℝ) (ht : 0 ≤ t) (α : ℝ) (hα : α ∈ Ioo (1 : ℝ) 2) : 0 ≤ H t α := by
  have h0 : toReal 1180591620717411303424 = 0 := by
    rw [toReal_eq_nat_div _ 0 (by decide +kernel)]; norm_num
  have h1 : toReal 1180591620717478412288 = 1 := by
    rw [toReal_eq_nat_div _ S (by decide +kernel)]; exact div_self S_pos.ne'
  have h118 : toReal 1180591620717503578112 = 11 / 8 := by
    rw [toReal_eq_nat_div _ 92274688 (by decide +kernel)]; norm_num [S]
  have h2 : toReal 1180591620717545521152 = 2 := by
    rw [toReal_eq_nat_div _ (2 * S) (by decide +kernel)]
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ S_pos.ne']
  have h3 : toReal 1180591620717612630016 = 3 := by
    rw [toReal_eq_nat_div _ (3 * S) (by decide +kernel)]
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ S_pos.ne']
  have h6 : toReal 1180591620717813956608 = 6 := by
    rw [toReal_eq_nat_div _ (6 * S) (by decide +kernel)]
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ S_pos.ne']
  have h10 : toReal 1180591620718082392064 = 10 := by
    rw [toReal_eq_nat_div _ (10 * S) (by decide +kernel)]
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ S_pos.ne']
  have hα1 : (1 : ℝ) ≤ α := hα.1.le
  have hα2 : α ≤ 2 := hα.2.le
  by_cases ht1 : t ≤ 1
  · exact checkRegion_sound reg1_ok (by rw [h0]; exact ht) (by rw [h1]; exact ht1) hα
      (by rw [h1]; exact hα1) (by rw [h2]; exact hα2)
  · push Not at ht1
    by_cases ht2 : t ≤ 2
    · by_cases ha : α ≤ 11 / 8
      · exact checkRegion_sound reg2a1_ok (by rw [h1]; exact ht1.le) (by rw [h2]; exact ht2) hα
          (by rw [h1]; exact hα1) (by rw [h118]; exact ha)
      · push Not at ha
        exact checkRegion_sound reg2a2_ok (by rw [h1]; exact ht1.le) (by rw [h2]; exact ht2) hα
          (by rw [h118]; exact ha.le) (by rw [h2]; exact hα2)
    · push Not at ht2
      by_cases ht3 : t ≤ 3
      · exact checkRegion_sound reg2b_ok (by rw [h2]; exact ht2.le) (by rw [h3]; exact ht3) hα
          (by rw [h1]; exact hα1) (by rw [h2]; exact hα2)
      · push Not at ht3
        by_cases ht6 : t ≤ 6
        · exact checkRegion_sound reg3_ok (by rw [h3]; exact ht3.le) (by rw [h6]; exact ht6) hα
            (by rw [h1]; exact hα1) (by rw [h2]; exact hα2)
        · push Not at ht6
          by_cases ht10 : t ≤ 10
          · exact checkRegion_sound reg4_ok (by rw [h6]; exact ht6.le) (by rw [h10]; exact ht10) hα
              (by rw [h1]; exact hα1) (by rw [h2]; exact hα2)
          · push Not at ht10
            exact checkTail16_sound tail16_ok ht10.le hα

theorem main_proof :
    ∀ δ : ℝ, 1 < δ → ∀ t : ℝ, AntitoneOn (fun α : ℝ => OMA.S_mo_363667.ft δ t α) (Set.Ioo 1 2) :=
  main_of_H_nonneg H_nonneg

end OMA.P_mo_363667

theorem OMA.solution : type_of% @OMA.S_mo_363667.main := OMA.P_mo_363667.main_proof
