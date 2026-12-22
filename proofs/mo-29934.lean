import OMAStatements.S_mo_29934
open Real

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace OMA.P_mo_29934

open OMA.S_mo_29934

variable {Ω : Type}

theorem num_ineq : exp (1 / 3) < exp 1 - 1 := by
  have h3 : exp (1 / 3) ^ 3 = exp 1 := by
    rw [← exp_nat_mul]
    norm_num
  have hlt := exp_one_lt_d9
  have hgt := exp_one_gt_d9
  by_contra hcon
  have hcon := not_lt.mp hcon
  have h17 : (1.7 : ℝ) ≤ exp (1 / 3) := by linarith
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1.7) h17 3
  norm_num at h
  linarith

theorem gbm_sq (W : ℝ≥0 → Ω → ℝ) (t : ℝ) (x : Ω) :
    gbm 1 1 W t x ^ 2 = exp (2 * W t.toNNReal x - t) := by
  unfold gbm
  rw [one_mul, sq, ← exp_add]
  congr 1
  ring

theorem meas_G [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} (hm : Measurable (Function.uncurry W)) :
    Measurable (fun p : Ω × ℝ => exp (2 * W p.2.toNNReal p.1 - p.2)) := by
  have h1 : Measurable (fun p : Ω × ℝ => (p.2.toNNReal, p.1)) :=
    (measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst
  have h2 : Measurable (fun p : Ω × ℝ => W p.2.toNNReal p.1) := hm.comp h1
  exact measurable_exp.comp ((measurable_const.mul h2).sub measurable_snd)

theorem inner_lintegral [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) {t : ℝ}
    (ht : 0 ≤ t) :
    ∫⁻ x, ENNReal.ofReal (exp (2 * W t.toNNReal x - t)) ∂P = ENNReal.ofReal (exp t) := by
  have hlaw := hW.hasLaw_eval t.toNNReal
  have ht' : ((t.toNNReal : ℝ≥0) : ℝ) = t := coe_toNNReal t ht
  rw [hlaw.lintegral_comp (f := fun y : ℝ => ENNReal.ofReal (exp (2 * y - t)))
    (Measurable.aemeasurable (by fun_prop))]
  have hexp : ∀ y : ℝ, exp (2 * y - t) = exp (-t) * exp (2 * y) := by
    intro y
    rw [← exp_add]
    congr 1
    ring
  have hint : Integrable (fun y : ℝ => exp (2 * y - t)) (gaussianReal 0 t.toNNReal) := by
    simp_rw [hexp]
    exact (integrable_exp_mul_gaussianReal 2).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun y => (exp_pos _).le)]
  congr 1
  simp_rw [hexp]
  rw [integral_const_mul]
  have hm := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := t.toNNReal)) 2
  simp only [mgf] at hm
  rw [hm, ht', ← exp_add]
  congr 1
  ring

theorem tonelli [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hm : Measurable (Function.uncurry W)) :
    ∫⁻ x, (∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (exp (2 * W t.toNNReal x - t))) ∂P
      = ENNReal.ofReal (exp 1 - 1) := by
  have hf : AEMeasurable (Function.uncurry fun (x : Ω) (t : ℝ) =>
      ENNReal.ofReal (exp (2 * W t.toNNReal x - t)))
      (P.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) :=
    (ENNReal.measurable_ofReal.comp (meas_G hm)).aemeasurable
  rw [lintegral_lintegral_swap hf]
  have h1 : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ∫⁻ x, ENNReal.ofReal (exp (2 * W t.toNNReal x - t)) ∂P = ENNReal.ofReal (exp t) :=
    fun t ht => inner_lintegral hW ht.1.le
  rw [setLIntegral_congr_fun measurableSet_Ioc h1]
  have hint : IntegrableOn exp (Set.Ioc (0 : ℝ) 1) :=
    (continuous_exp.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun t => (exp_pos t).le)]
  congr 1
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_exp]
  simp

theorem integral_eq [MeasurableSpace Ω] (W : ℝ≥0 → Ω → ℝ) (hm : Measurable (Function.uncurry W)) (x : Ω) :
    ∫ t in (0 : ℝ)..1, gbm 1 1 W t x ^ 2 =
      (∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (exp (2 * W t.toNNReal x - t))).toReal := by
  simp only [gbm_sq]
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun t => (exp_pos _).le)
    (((meas_G hm).comp measurable_prodMk_left).aestronglyMeasurable)

theorem sq_eq [MeasurableSpace Ω] (W : ℝ≥0 → Ω → ℝ) (hm : Measurable (Function.uncurry W)) (x : Ω) :
    realizedVol 1 1 W 1 x ^ 2 =
      (∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (exp (2 * W t.toNNReal x - t))).toReal := by
  unfold realizedVol
  rw [integral_eq W hm x, one_div_one, one_mul, sq_sqrt ENNReal.toReal_nonneg]

theorem second_moment [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hm : Measurable (Function.uncurry W)) :
    ∫ x, realizedVol 1 1 W 1 x ^ 2 ∂P = exp 1 - 1 := by
  have hF : Measurable (fun x : Ω => ∫⁻ t in Set.Ioc (0 : ℝ) 1,
      ENNReal.ofReal (exp (2 * W t.toNNReal x - t))) :=
    (ENNReal.measurable_ofReal.comp (meas_G hm)).lintegral_prod_right'
  have hT := tonelli hW hm
  simp_rw [sq_eq W hm]
  rw [integral_toReal hF.aemeasurable (ae_lt_top hF (by rw [hT]; exact ENNReal.ofReal_ne_top)), hT,
    ENNReal.toReal_ofReal (sub_nonneg.2 (one_le_exp (by norm_num)))]

end OMA.P_mo_29934

open OMA.S_mo_29934

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_29934.main) := by
  intro h
  obtain ⟨Ω, mΩ, P, hP, W, hW, hm, hid⟩ := h 1 1 1 one_pos one_pos one_pos
  have h1 : ∫ x, realizedVol 1 1 W 1 x ^ 2 ∂P = exp 1 - 1 :=
    OMA.P_mo_29934.second_moment hW hm
  have hcont : Continuous (fun y : ℝ => y ^ 2) := by fun_prop
  have e1 := integral_map (μ := P) (φ := realizedVol 1 1 W 1) hid.aemeasurable_fst
    (f := fun y : ℝ => y ^ 2) hcont.aestronglyMeasurable
  rw [hid.map_eq, integral_map hid.aemeasurable_snd hcont.aestronglyMeasurable] at e1
  have h3 : ∫ z, (1 * exp (1 * √ (1 / 3) * z - 1 ^ 2 * 1 / 6)) ^ 2
      ∂(gaussianReal 0 1) = exp (1 / 3) := by
    have e : ∀ z : ℝ, (1 * exp (1 * √ (1 / 3) * z - 1 ^ 2 * 1 / 6)) ^ 2 =
        exp (-(1 / 3)) * exp ((2 * √ (1 / 3)) * z) := by
      intro z
      rw [one_mul, sq, ← exp_add, ← exp_add]
      congr 1
      ring
    simp_rw [e]
    rw [integral_const_mul]
    have hm' := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (2 * √ (1 / 3))
    simp only [mgf] at hm'
    rw [hm', ← exp_add]
    congr 1
    have hs : √ (1 / 3) ^ 2 = 1 / 3 := sq_sqrt (by norm_num)
    rw [mul_pow, hs]
    push_cast
    ring
  have h4 := OMA.P_mo_29934.num_ineq
  linarith
