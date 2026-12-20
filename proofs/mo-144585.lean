import OMAStatements.S_mo_144585

/-!
The symmetry argument is due to Nate Eldredge (https://mathoverflow.net/questions/144585).
For the integrability assertion, subtract the linear Gaussian regression on the
fixed-time observation and bound the square moment of its evaluation.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

noncomputable section

namespace OMA

private def squaredTime (x : ℝ) : ℝ≥0 := ⟨x ^ 2, sq_nonneg x⟩

private def regression (t s : ℝ≥0) : ℝ :=
  (min (s : ℝ) (t : ℝ)) / t

private def residual {Ω : Type} (W : ℝ≥0 → Ω → ℝ) (t s : ℝ≥0) (ω : Ω) : ℝ :=
  W s ω - regression t s * W t ω

private theorem regression_nonneg (t s : ℝ≥0) :
    0 ≤ regression t s :=
  div_nonneg (le_min s.coe_nonneg t.coe_nonneg) t.coe_nonneg

private theorem regression_le_one (t s : ℝ≥0) (ht : 0 < t) :
    regression t s ≤ 1 := by
  exact (div_le_iff₀ (by exact_mod_cast ht)).2 (by simp)

private theorem regression_mul (t s : ℝ≥0) (ht : 0 < t) :
    regression t s * (t : ℝ) = min (s : ℝ) (t : ℝ) := by
  unfold regression
  exact div_mul_cancel₀ _ (ne_of_gt (by exact_mod_cast ht))

private theorem continuous_regression (t : ℝ≥0) : Continuous (regression t) := by
  unfold regression
  fun_prop

section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ} (h : IsBrownianReal W P)

include h

omit [IsProbabilityMeasure P] in
private theorem eval_memLp (t : ℝ≥0) :
    MemLp (W t) 2 P :=
  (h.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval t).memLp_two

omit [IsProbabilityMeasure P] in
private theorem residual_memLp (t s : ℝ≥0) :
    MemLp (residual W t s) 2 P :=
  (eval_memLp h s).sub ((eval_memLp h t).const_mul (regression t s))

omit [IsProbabilityMeasure P] in
private theorem residual_mean (t s : ℝ≥0) :
    (∫ ω, residual W t s ω ∂P) = 0 := by
  unfold residual
  rw [integral_sub (h.toIsPreBrownianReal.integrable_eval s) ((h.toIsPreBrownianReal.integrable_eval t).const_mul _),
    integral_const_mul, h.toIsPreBrownianReal.integral_eval, h.toIsPreBrownianReal.integral_eval, mul_zero, sub_zero]

private theorem residual_indep (t s : ℝ≥0) (ht : 0 < t) :
    IndepFun (residual W t s) (W t) P := by
  let fst := ContinuousLinearMap.fst ℝ ℝ ℝ
  let snd := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hG : HasGaussianLaw (fun ω ↦ (residual W t s ω, W t ω)) P := by
    have hG₀ := (h.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_prodMk (s := s) (t := t)).map
      ((fst - regression t s • snd).prod snd)
    exact hG₀
  refine hG.indepFun_of_covariance_eq_zero ?_
  change cov[fun ω ↦ W s ω - regression t s * W t ω, W t; P] = 0
  rw [covariance_fun_sub_left (eval_memLp h s) ((eval_memLp h t).const_mul _) (eval_memLp h t),
    covariance_const_mul_left, h.toIsPreBrownianReal.covariance_eval, h.toIsPreBrownianReal.covariance_eval, min_self, regression_mul t s ht]
  rw [NNReal.coe_min, sub_self]

omit [IsProbabilityMeasure P] in
private theorem eval_sq (s : ℝ≥0) :
    (∫ ω, W s ω ^ 2 ∂P) = (s : ℝ) := by
  have hr := h.toIsPreBrownianReal.covariance_eval s s
  rw [covariance_self (h.toIsPreBrownianReal.aemeasurable s), variance_eq_integral (h.toIsPreBrownianReal.aemeasurable s),
    h.toIsPreBrownianReal.integral_eval, min_self] at hr
  simpa only [sub_zero] using hr

private theorem residual_sq_le (t s : ℝ≥0) (ht : 0 < t) :
    (∫ ω, residual W t s ω ^ 2 ∂P) ≤ (s : ℝ) := by
  have hm := (residual_memLp h t s).aemeasurable
  rw [← show Var[residual W t s; P] = (∫ ω, residual W t s ω ^ 2 ∂P) by
    simpa only [residual_mean h, sub_zero] using variance_eq_integral hm,
    ← covariance_self hm]
  change cov[fun ω ↦ W s ω - regression t s * W t ω,
    fun ω ↦ W s ω - regression t s * W t ω; P] ≤ (s : ℝ)
  have hs := eval_memLp h s
  have hct := (eval_memLp h t).const_mul (regression t s)
  rw [covariance_fun_sub_fun_sub hs hct hs hct, covariance_const_mul_right,
    covariance_const_mul_left, covariance_const_mul_left, covariance_const_mul_right,
    h.toIsPreBrownianReal.covariance_eval, h.toIsPreBrownianReal.covariance_eval, h.toIsPreBrownianReal.covariance_eval, h.toIsPreBrownianReal.covariance_eval,
    min_self, min_self]
  simp only [NNReal.coe_min, min_comm (t : ℝ) (s : ℝ)]
  rw [← regression_mul t s ht]
  nlinarith [mul_nonneg (sq_nonneg (regression t s)) t.coe_nonneg]

end

private def timeIndex (n : ℕ) (x : ℝ) : ℕ :=
  ⌊x ^ 2 * ((n : ℝ) + 1)⌋₊

private def gridTime (n k : ℕ) : ℝ≥0 :=
  (k : ℝ≥0) / ((n : ℝ≥0) + 1)

private theorem measurable_timeIndex (n : ℕ) : Measurable (timeIndex n) :=
  Measurable.nat_floor (by fun_prop)

private theorem gridTime_le (n : ℕ) (x : ℝ) :
    (gridTime n (timeIndex n x) : ℝ) ≤ x ^ 2 := by
  change (↑(timeIndex n x) : ℝ) / ((n : ℝ) + 1) ≤ x ^ 2
  exact (div_le_iff₀ (by positivity)).2 (Nat.floor_le (by positivity))

private theorem gridTime_error (n : ℕ) (x : ℝ) :
    x ^ 2 - ((n : ℝ) + 1)⁻¹ ≤ (gridTime n (timeIndex n x) : ℝ) := by
  change x ^ 2 - ((n : ℝ) + 1)⁻¹ ≤ (↑(timeIndex n x) : ℝ) / ((n : ℝ) + 1)
  rw [le_div_iff₀ (by positivity), sub_mul, inv_mul_cancel₀ (by positivity)]
  have hf := Nat.lt_floor_add_one (x ^ 2 * ((n : ℝ) + 1))
  unfold timeIndex
  linarith

private theorem gridTime_tendsto (x : ℝ) :
    Tendsto (fun n ↦ gridTime n (timeIndex n x)) atTop (𝓝 (squaredTime x)) := by
  apply (NNReal.tendsto_coe).1
  have hi : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun n : ℕ ↦ le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))
      tendsto_natCast_atTop_atTop)
  have hl : Tendsto (fun n : ℕ ↦ x ^ 2 - ((n : ℝ) + 1)⁻¹) atTop (𝓝 (x ^ 2)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun n ↦ gridTime_error n x) (fun n ↦ gridTime_le n x)

section Partitions

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

private def timeCell (n k : ℕ) : Set ℝ := timeIndex n ⁻¹' {k}

private theorem measurableSet_timeCell (n k : ℕ) : MeasurableSet (timeCell n k) :=
  (measurableSet_singleton k).preimage (measurable_timeIndex n)

omit [MeasurableSpace Ω] in
private theorem time_partition (n : ℕ) (Y : Ω → ℝ) :
    (⋃ k, Y ⁻¹' timeCell n k) = Set.univ := by
  ext ω
  simp [timeCell]

omit [MeasurableSpace Ω] in
private theorem time_disjoint (n : ℕ) (Y : Ω → ℝ) :
    Pairwise (Function.onFun Disjoint (fun k ↦ Y ⁻¹' timeCell n k)) := by
  intro i j hij
  refine Set.disjoint_left.2 (fun ω hi hj ↦ hij ?_)
  exact (show timeIndex n (Y ω) = i from hi).symm.trans
    (show timeIndex n (Y ω) = j from hj)

private theorem lintegral_indep_restrict
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : Measurable Y) (h : IndepFun X Y P)
    {A : Set ℝ} (hA : MeasurableSet A) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ ω in Y ⁻¹' A, g (X ω) ∂P) = (∫⁻ ω, g (X ω) ∂P) * P (Y ⁻¹' A) := by
  classical
  let χ := A.indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞))
  have hχ : Measurable χ := measurable_const.indicator hA
  have hprod : ∀ ω, g (X ω) * χ (Y ω) =
      (Y ⁻¹' A).indicator (fun ω ↦ g (X ω)) ω := by
    intro ω
    by_cases hw : Y ω ∈ A <;> simp [χ, hw]
  have hχeq : (fun ω ↦ χ (Y ω)) =
      (Y ⁻¹' A).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    funext ω
    by_cases hw : Y ω ∈ A <;> simp [χ, hw]
  rw [← lintegral_indicator (hA.preimage hY)]
  simp_rw [← hprod]
  have heq := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
    (hg.comp_aemeasurable hX) (hχ.comp hY).aemeasurable (h.comp hg hχ)
  change (∫⁻ ω, g (X ω) * χ (Y ω) ∂P) =
    (∫⁻ ω, g (X ω) ∂P) * (∫⁻ ω, χ (Y ω) ∂P) at heq
  rw [heq, hχeq, lintegral_indicator_const (hA.preimage hY), one_mul]

private theorem integral_indep_restrict
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : Measurable Y) (h : IndepFun X Y P)
    {A : Set ℝ} (hA : MeasurableSet A) :
    (∫ ω in Y ⁻¹' A, X ω ∂P) = (∫ ω, X ω ∂P) * P.real (Y ⁻¹' A) := by
  classical
  let χ := A.indicator (fun _ : ℝ ↦ (1 : ℝ))
  have hχ : Measurable χ := measurable_const.indicator hA
  have hprod : ∀ ω, X ω * χ (Y ω) = (Y ⁻¹' A).indicator X ω := by
    intro ω
    by_cases hw : Y ω ∈ A <;> simp [χ, hw]
  have hχeq : (fun ω ↦ χ (Y ω)) =
      (Y ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) := by
    funext ω
    by_cases hw : Y ω ∈ A <;> simp [χ, hw]
  rw [← integral_indicator (hA.preimage hY)]
  simp_rw [← hprod]
  have hp := (h.comp measurable_id hχ).integral_mul_eq_mul_integral
    hX.aestronglyMeasurable (hχ.comp hY).aestronglyMeasurable
  change (∫ ω, X ω * χ (Y ω) ∂P) =
    (∫ ω, X ω ∂P) * (∫ ω, χ (Y ω) ∂P) at hp
  rw [hp, hχeq, integral_indicator (hA.preimage hY), integral_const, smul_eq_mul, mul_one]
  simp only [measureReal_def, Measure.restrict_apply_univ]

end Partitions

section Evaluation

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ} (h : IsBrownianReal W P) {t : ℝ≥0}

private def gridResidual (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (Y : Ω → ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  residual W t (gridTime n (timeIndex n (Y ω))) ω

include h in
omit [IsProbabilityMeasure P] in
private theorem gridResidual_aemeasurable {Y : Ω → ℝ} (hY : Measurable Y) (n : ℕ) :
    AEMeasurable (gridResidual W t Y n) P := by
  have hp := time_partition n Y
  rw [← Measure.restrict_univ (μ := P), ← hp]
  apply AEMeasurable.iUnion
  intro k
  have hm := (measurableSet_timeCell n k).preimage hY
  refine (residual_memLp h t (gridTime n k)).aemeasurable.restrict.congr ?_
  apply (ae_restrict_iff' hm).2
  exact Filter.Eventually.of_forall (fun ω hw ↦ by
    have : timeIndex n (Y ω) = k := hw
    simp [gridResidual, this])

include h in
private theorem gridResidual_sq_bound
    {Y : Ω → ℝ} (hY : Measurable Y) (hEq : W t =ᵐ[P] Y) (ht : 0 < t) (n : ℕ) :
    (∫⁻ ω, ENNReal.ofReal (gridResidual W t Y n ω ^ 2) ∂P) ≤ (t : ℝ≥0∞) := by
  let cell : ℕ → Set Ω := fun k ↦ Y ⁻¹' timeCell n k
  have hm (k : ℕ) : MeasurableSet (cell k) := (measurableSet_timeCell n k).preimage hY
  have hd := time_disjoint n Y
  have hp := time_partition n Y
  calc
    _ = ∑' k : ℕ, ∫⁻ ω in cell k, ENNReal.ofReal (gridResidual W t Y n ω ^ 2) ∂P := by
      rw [← lintegral_iUnion hm hd, hp, Measure.restrict_univ]
    _ ≤ ∑' k : ℕ, ∫⁻ ω in cell k, ENNReal.ofReal (Y ω ^ 2) ∂P := by
      refine ENNReal.tsum_le_tsum (fun k ↦ ?_)
      have hmZ := residual_memLp h t (gridTime n k)
      have hI : IndepFun (residual W t (gridTime n k)) Y P :=
        (residual_indep h t (gridTime n k) ht).congr (EventuallyEq.rfl) hEq
      have hsq : (∫⁻ ω, ENNReal.ofReal (residual W t (gridTime n k) ω ^ 2) ∂P) ≤
          ENNReal.ofReal (gridTime n k : ℝ) := by
        have hi := (memLp_two_iff_integrable_sq hmZ.1).1 hmZ
        rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall
          (fun ω ↦ sq_nonneg (residual W t (gridTime n k) ω)))]
        exact ENNReal.ofReal_le_ofReal (residual_sq_le h t (gridTime n k) ht)
      calc
        _ = ∫⁻ ω in cell k, ENNReal.ofReal (residual W t (gridTime n k) ω ^ 2) ∂P := by
          apply lintegral_congr_ae
          apply (ae_restrict_iff' (hm k)).2
          exact Eventually.of_forall (fun ω hw ↦ by
            have : timeIndex n (Y ω) = k := hw
            simp [gridResidual, this])
        _ = (∫⁻ ω, ENNReal.ofReal (residual W t (gridTime n k) ω ^ 2) ∂P) * P (cell k) :=
          lintegral_indep_restrict hmZ.aemeasurable hY hI
            (measurableSet_timeCell n k) (g := fun x : ℝ ↦ ENNReal.ofReal (x ^ 2)) (by fun_prop)
        _ ≤ ENNReal.ofReal (gridTime n k : ℝ) * P (cell k) := by gcongr
        _ = ∫⁻ _ in cell k, ENNReal.ofReal (gridTime n k : ℝ) ∂P := by
          rw [lintegral_const, Measure.restrict_apply_univ]
        _ ≤ ∫⁻ ω in cell k, ENNReal.ofReal (Y ω ^ 2) ∂P := by
          apply lintegral_mono_ae
          apply (ae_restrict_iff' (hm k)).2
          exact Eventually.of_forall (fun ω hw ↦ ENNReal.ofReal_le_ofReal (by
            have hk : timeIndex n (Y ω) = k := hw
            simpa only [hk] using gridTime_le n (Y ω)))
    _ = ∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂P := by
      rw [← lintegral_iUnion hm hd, hp, Measure.restrict_univ]
    _ = (t : ℝ≥0∞) := by
      have heq : (fun ω ↦ ENNReal.ofReal (W t ω ^ 2)) =ᵐ[P]
          (fun ω ↦ ENNReal.ofReal (Y ω ^ 2)) :=
        hEq.fun_comp (fun x : ℝ ↦ ENNReal.ofReal (x ^ 2))
      rw [← lintegral_congr_ae heq]
      have hmem := eval_memLp h t
      rw [← ofReal_integral_eq_lintegral_ofReal ((memLp_two_iff_integrable_sq hmem.1).1 hmem)
        (Eventually.of_forall (fun ω ↦ sq_nonneg (W t ω))), eval_sq h,
        ENNReal.ofReal_coe_nnreal]

include h in
private theorem gridResidual_mean
    {Y : Ω → ℝ} (hY : Measurable Y) (hEq : W t =ᵐ[P] Y) (ht : 0 < t) (n : ℕ)
    (hfi : Integrable (gridResidual W t Y n) P) :
    (∫ ω, gridResidual W t Y n ω ∂P) = 0 := by
  let cell : ℕ → Set Ω := fun k ↦ Y ⁻¹' timeCell n k
  have hm (k : ℕ) : MeasurableSet (cell k) := (measurableSet_timeCell n k).preimage hY
  have hd := time_disjoint n Y
  have hp := time_partition n Y
  calc
    _ = ∑' k : ℕ, ∫ ω in cell k, gridResidual W t Y n ω ∂P := by
      rw [← integral_iUnion hm hd, hp, Measure.restrict_univ]
      rw [hp]
      exact hfi.integrableOn
    _ = 0 := by
      simp only [show ∀ k : ℕ, (∫ ω in cell k, gridResidual W t Y n ω ∂P) = 0 by
        intro k
        have hmZ := residual_memLp h t (gridTime n k)
        have hi := (residual_indep h t (gridTime n k) ht).congr (EventuallyEq.rfl) hEq
        calc
          _ = ∫ ω in cell k, residual W t (gridTime n k) ω ∂P :=
            setIntegral_congr_fun (hm k) (fun ω hw ↦ by
              have : timeIndex n (Y ω) = k := hw
              simp [gridResidual, this])
          _ = (∫ ω, residual W t (gridTime n k) ω ∂P) * P.real (cell k) :=
            integral_indep_restrict hmZ.aemeasurable hY hi (measurableSet_timeCell n k)
          _ = 0 := by rw [residual_mean h, zero_mul], tsum_zero]

end Evaluation

section Limit

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure P] in
private theorem eLpNorm_two_eq {f : Ω → ℝ} :
    eLpNorm f 2 P = (∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂P) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  have ht : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [ht]
  simp only [ENNReal.rpow_two, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
    sq_abs]

omit [IsProbabilityMeasure P] in
private theorem unifIntegrable_one_of_bound_two
    {f : ℕ → Ω → ℝ} (hf : ∀ n, AEStronglyMeasurable (f n) P)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hb : ∀ n, eLpNorm (f n) 2 P ≤ C) :
    UnifIntegrable f 1 P := by
  intro ε hε
  let g : ℝ → ℝ≥0∞ := fun δ ↦ C * ENNReal.ofReal δ ^ (1 / 2 : ℝ)
  have hg : Continuous g :=
    (ENNReal.continuous_const_mul hC).comp
      (ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal)
  have ho : IsOpen {δ : ℝ | g δ < ENNReal.ofReal ε} := isOpen_lt hg continuous_const
  have hz : 0 ∈ {δ : ℝ | g δ < ENNReal.ofReal ε} := by
    simpa [g, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using hε
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 ho 0 hz
  have hsmall : g (r / 2) ≤ ENNReal.ofReal ε := by
    apply le_of_lt
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    linarith
  refine ⟨r / 2, half_pos hr, fun n s hs hμs ↦ ?_⟩
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hs]
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (hf n).restrict).trans ?_
  have he : 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by norm_num
  rw [Measure.restrict_apply_univ, he]
  refine le_trans ?_ hsmall
  change _ ≤ C * ENNReal.ofReal (r / 2) ^ (1 / 2 : ℝ)
  exact mul_le_mul' ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hb n))
    (ENNReal.rpow_le_rpow hμs (by norm_num))

private theorem residual_random_eval
    (h : IsBrownianReal W P) (t : ℝ≥0) (ht : 0 < t) :
    Integrable (fun ω ↦ residual W t (squaredTime (W t ω)) ω) P ∧
      (∫ ω, residual W t (squaredTime (W t ω)) ω ∂P) = 0 := by
  let hx := h.toIsPreBrownianReal.aemeasurable t
  let Y := hx.mk (W t)
  let F := gridResidual W t Y
  let G := fun ω ↦ residual W t (squaredTime (W t ω)) ω
  let C : ℝ≥0∞ := (t : ℝ≥0∞) ^ (1 / 2 : ℝ)
  have hC : C ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    ENNReal.coe_ne_top
  have hmF : ∀ n, AEStronglyMeasurable (F n) P :=
    fun n ↦ (gridResidual_aemeasurable h hx.measurable_mk n).aestronglyMeasurable
  have hb : ∀ n, eLpNorm (F n) 2 P ≤ C := by
    intro n
    rw [eLpNorm_two_eq]
    exact ENNReal.rpow_le_rpow (gridResidual_sq_bound h hx.measurable_mk hx.ae_eq_mk ht n)
      (by norm_num)
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ F n ω) atTop (𝓝 (G ω)) := by
    filter_upwards [h.cont, hx.ae_eq_mk] with ω hc heq
    have cont : Continuous (fun s ↦ residual W t s ω) :=
      hc.sub ((continuous_regression t).mul continuous_const)
    have heq' : Y ω = W t ω := heq.symm
    change Tendsto (fun n ↦ residual W t (gridTime n (timeIndex n (Y ω))) ω)
      atTop (𝓝 (residual W t (squaredTime (W t ω)) ω))
    rw [heq']
    exact (cont.tendsto (squaredTime (W t ω))).comp (gridTime_tendsto (W t ω))
  have hmG : AEStronglyMeasurable G P :=
    (aemeasurable_of_tendsto_metrizable_ae' (fun n ↦ (hmF n).aemeasurable) hlim).aestronglyMeasurable
  have hLp : MemLp G 2 P := ⟨hmG,
    ((Lp.eLpNorm_lim_le_liminf_eLpNorm hmF G hlim).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall hb).frequently)).trans_lt
        (lt_top_iff_ne_top.mpr hC)⟩
  have hg : Integrable G P := hLp.integrable (by norm_num)
  have hfi (n : ℕ) : Integrable (F n) P :=
    (show MemLp (F n) 2 P from ⟨hmF n, (hb n).trans_lt (lt_top_iff_ne_top.mpr hC)⟩).integrable
      (by norm_num)
  have hL1 := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hmF
    (memLp_one_iff_integrable.mpr hg) (unifIntegrable_one_of_bound_two hmF hC hb) hlim
  have hL := tendsto_integral_of_L1' G hmG (Eventually.of_forall hfi) hL1
  have he (n : ℕ) : (∫ ω, F n ω ∂P) = 0 :=
    gridResidual_mean h hx.measurable_mk hx.ae_eq_mk ht n (hfi n)
  simp only [he] at hL
  exact ⟨hg, tendsto_nhds_unique hL tendsto_const_nhds⟩

omit [IsProbabilityMeasure P] in
private theorem linear_random_eval
    (h : IsBrownianReal W P) (t : ℝ≥0) (ht : 0 < t) :
    Integrable (fun ω ↦ regression t (squaredTime (W t ω)) * W t ω) P ∧
      (∫ ω, regression t (squaredTime (W t ω)) * W t ω ∂P) = 0 := by
  let g : ℝ → ℝ := fun x ↦ regression t (squaredTime x) * x
  have hT : Continuous squaredTime := by
    exact (continuous_id.pow 2).subtype_mk (fun x ↦ sq_nonneg x)
  have hg : Continuous g := ((continuous_regression t).comp hT).mul continuous_id
  have ho (x : ℝ) : g (-x) = -g x := by
    have hsq : squaredTime (-x) = squaredTime x := by
      ext
      simp [squaredTime]
    simp [g, hsq]
  have hi : Integrable (g ∘ W t) P := by
    apply (h.toIsPreBrownianReal.integrable_eval t).norm.mono'
      (hg.measurable.comp_aemeasurable (h.toIsPreBrownianReal.aemeasurable t)).aestronglyMeasurable
    exact Eventually.of_forall (fun ω ↦ by
      change |regression t (squaredTime (W t ω)) * W t ω| ≤ |W t ω|
      rw [abs_mul, abs_of_nonneg (regression_nonneg _ _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (regression_le_one _ _ ht))
  have hl := h.toIsPreBrownianReal.hasLaw_eval t
  have hn : HasLaw (-W t) (gaussianReal 0 t) P := by simpa only [neg_zero] using gaussianReal_neg hl
  have he := (hl.integral_comp hg.measurable.aestronglyMeasurable).trans
    (hn.integral_comp hg.measurable.aestronglyMeasurable).symm
  change (∫ ω, g (W t ω) ∂P) = (∫ ω, g (-W t ω) ∂P) at he
  simp_rw [ho, integral_neg] at he
  exact ⟨hi, by linarith⟩

end Limit

end OMA

open OMA in
theorem OMA.solution : type_of% @OMA.S_mo_144585.main := by
  intro Ω mΩ P _ W h t
  change Integrable (fun ω ↦ W (squaredTime (W t ω)) ω) P ∧
    (∫ ω, W (squaredTime (W t ω)) ω ∂P) = 0
  rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with rfl | ht
  · have hz : (fun ω ↦ W (squaredTime (W 0 ω)) ω) =ᵐ[P] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [h.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω
      have ht0 : squaredTime (W 0 ω) = 0 := by
        apply NNReal.eq
        change W 0 ω ^ 2 = 0
        simp [hω]
      simpa only [ht0] using hω
    exact ⟨(integrable_congr hz).2 (integrable_const 0), (integral_congr_ae hz).trans (integral_zero Ω ℝ)⟩
  · obtain ⟨hRi, hR⟩ := residual_random_eval h t ht
    obtain ⟨hMi, hM⟩ := linear_random_eval h t ht
    have he : (fun ω ↦ W (squaredTime (W t ω)) ω) =
        (fun ω ↦ residual W t (squaredTime (W t ω)) ω) +
        (fun ω ↦ regression t (squaredTime (W t ω)) * W t ω) := by
      funext ω
      simp [residual]
    rw [he]
    refine ⟨hRi.add hMi, ?_⟩
    change (∫ ω, residual W t (squaredTime (W t ω)) ω +
      regression t (squaredTime (W t ω)) * W t ω ∂P) = 0
    rw [integral_add hRi hMi, hR, hM, add_zero]

