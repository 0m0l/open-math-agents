import OMAStatements.S_mo_391838

open OMA.S_mo_391838
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace OMA.P_mo_391838

lemma drift_nonneg (y : ℝ) : 0 ≤ drift y := by
  unfold drift
  positivity

lemma drift_le_one (y : ℝ) : drift y ≤ 1 := by
  unfold drift
  have h : 1 ≤ Real.sqrt (Real.sqrt (1 + y^2)) := by
    rw [Real.one_le_sqrt, Real.one_le_sqrt]
    nlinarith [sq_nonneg y]
  exact inv_le_one_of_one_le₀ h

lemma drift_meas : Measurable drift := by
  unfold drift
  fun_prop

lemma drift_lower (r y : ℝ) (hr : 1 ≤ r) :
    (1 - y^2 / (2 * r^4)) / (2*r) ≤ drift y := by
  have hrp : 0 < r := by linarith
  have hden : 0 < 2 * r^4 := by positivity
  by_cases hy : y^2 ≤ 2*r^4
  · have h : Real.sqrt (Real.sqrt (1 + y^2)) ≤ 2*r := by
      rw [Real.sqrt_le_iff]
      refine ⟨by linarith, ?_⟩
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have hm : 1 ≤ r^4 := one_le_pow₀ hr
      nlinarith
    have hd : 0 < Real.sqrt (Real.sqrt (1 + y^2)) := by positivity
    calc
      _ ≤ 1 / (2*r) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have : 0 ≤ y^2 / (2*r^4) := by positivity
        linarith
      _ ≤ drift y := by
        unfold drift
        rw [one_div]
        exact (inv_le_inv₀ (by positivity : 0 < 2*r) hd).2 h
  · have h : 1 - y^2 / (2*r^4) ≤ 0 := by
      have : 1 ≤ y^2 / (2*r^4) := (le_div_iff₀ hden).2 (by linarith)
      linarith
    exact (div_nonpos_of_nonpos_of_nonneg h (by positivity)).trans (drift_nonneg y)

lemma gaussian_sq (v : ℝ≥0) : ∫ x, x^2 ∂gaussianReal 0 v = (v : ℝ) := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral (show AEMeasurable (fun x : ℝ => x) (gaussianReal 0 v) from measurable_id.aemeasurable), integral_id_gaussianReal] at h
  simpa using h

end OMA.P_mo_391838

open OMA.P_mo_391838

theorem OMA.solution : type_of% @OMA.S_mo_391838.main := by
  intro Ω _ P _ W₁ W₂ h₁ h₂ m₁ m₂ _
  rintro ⟨C,D,hC,hD,H⟩
  let r : ℝ := 8*(1+(C:ℝ)*(D:ℝ))
  have hr : 1 ≤ r := by
    dsimp [r]
    nlinarith [mul_nonneg C.coe_nonneg D.coe_nonneg]
  have hrp : 0 < r := by linarith
  let t : ℝ≥0 := ⟨r^4, by positivity⟩
  have ht : 0 < t := by change 0 < r^4; positivity
  let μ := volume.restrict (Icc (0 : ℝ) (t : ℝ))
  let f : ℝ × Ω → ℝ := fun p => drift (W₂ p.1.toNNReal p.2)
  have mf : Measurable f := drift_meas.comp (m₂.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))
  have I : Integrable f (μ.prod P) := by
    apply (integrable_const (1 : ℝ)).mono' mf.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (drift_nonneg _)]
      exact drift_le_one _
  have mfleft : Measurable (fun ω => ∫ s, f (s,ω) ∂μ) :=
    mf.stronglyMeasurable.integral_prod_left'.measurable
  have mh : Measurable (horizontal W₁ W₂ t) := by
    exact (m₁.comp (measurable_const.prodMk measurable_id)).add mfleft
  have mi : Integrable (horizontal W₁ W₂ t) P :=
    (h₁.toIsPreBrownianReal.integrable_eval t).add I.integral_prod_right
  have low : ∀ s : ℝ, s ∈ Icc 0 (t : ℝ) →
      1/(4*r) ≤ ∫ ω, f (s,ω) ∂P := by
    intro s hs
    have hl := h₂.toIsPreBrownianReal.hasLaw_eval s.toNNReal
    have ms : Measurable (W₂ s.toNNReal) :=
      m₂.comp (measurable_const.prodMk measurable_id)
    have isq : Integrable (fun ω => (W₂ s.toNNReal ω)^2) P := by
      have hi := (memLp_id_gaussianReal (μ := 0) (v := s.toNNReal) 2).integrable_sq
      rw [← hl.map_eq] at hi
      exact hi.comp_aemeasurable ms.aemeasurable
    have esq : ∫ ω, (W₂ s.toNNReal ω)^2 ∂P = s := by
      rw [← integral_map ms.aemeasurable (f := fun x : ℝ => x^2) (by fun_prop), hl.map_eq, gaussian_sq,
        Real.coe_toNNReal _ hs.1]
    have ifs : Integrable (fun ω => f (s,ω)) P := by
      apply (integrable_const (1 : ℝ)).mono' (mf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      exact Filter.Eventually.of_forall fun ω => by
        change ‖drift (W₂ s.toNNReal ω)‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (drift_nonneg _)]
        exact drift_le_one _
    have ib := ((integrable_const (1 : ℝ)).sub (isq.div_const (2*r^4))).div_const (2*r)
    have q := integral_mono ib ifs (fun ω => drift_lower r (W₂ s.toNNReal ω) hr)
    rw [integral_div, integral_sub' (integrable_const _) (isq.div_const _), integral_div, esq] at q
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at q
    apply le_trans _ q
    have ht' : s ≤ r^4 := hs.2
    have hh : s / (2*r^4) ≤ 1/2 := (div_le_iff₀ (by positivity)).2 (by linarith)
    calc
      _ = (1/2)/(2*r) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)
  have lower : r^4 * (1/(4*r)) ≤ ∫ ω, horizontal W₁ W₂ t ω ∂P := by
    unfold horizontal
    rw [integral_add (h₁.toIsPreBrownianReal.integrable_eval _) I.integral_prod_right,
      h₁.toIsPreBrownianReal.integral_eval, zero_add]
    change _ ≤ ∫ ω, ∫ s, f (s,ω) ∂μ ∂P
    rw [← integral_integral_swap I]
    have q := integral_mono_ae (integrable_const (1/(4*r))) I.integral_prod_left
      ((ae_restrict_mem measurableSet_Icc).mono low)
    have hm : μ.real univ = r^4 := by
      simp [μ, measureReal_def, Real.volume_Icc]
      rfl
    rw [integral_const, hm, smul_eq_mul] at q
    exact q
  let G := gaussianReal 0 (D*t)
  have msol : Measurable (solutionAt W₁ W₂ t) :=
    mh.prodMk (m₂.comp (measurable_const.prodMk measurable_id))
  have Ig : Integrable (fun z : ℝ × ℝ => z.1^2) ((C:ℝ≥0∞) • G.prod G) :=
    ((memLp_id_gaussianReal (μ := 0) (v := D*t) 2).integrable_sq.comp_fst G).smul_measure (by simp)
  have hh := H t ht
  have up := integral_mono_measure hh (Filter.Eventually.of_forall fun z : ℝ × ℝ => sq_nonneg z.1) Ig
  rw [integral_map msol.aemeasurable (by fun_prop), integral_smul_measure, integral_fun_fst (fun x : ℝ => x^2)] at up
  simp [G, gaussian_sq, probReal_univ, t, NNReal.coe_mul] at up
  change (∫ ω, (horizontal W₁ W₂ t ω)^2 ∂P) ≤ (C:ℝ)*((D:ℝ)*r^4) at up
  have ihsq : Integrable (fun ω => (horizontal W₁ W₂ t ω)^2) P :=
    (Ig.mono_measure hh).comp_aemeasurable msol.aemeasurable
  have upper := integral_mono mi ((integrable_const (r^2)).add (ihsq.div_const (r^2))) (fun ω => by
    have h := sq_nonneg (horizontal W₁ W₂ t ω - r^2)
    apply (sub_le_iff_le_add').1
    apply (le_div_iff₀ (by positivity : 0 < r^2)).2
    nlinarith [sq_nonneg (horizontal W₁ W₂ t ω - r^2)])
  rw [integral_add' (integrable_const _) (ihsq.div_const _), integral_div] at upper
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at upper
  have up' : (∫ ω, (horizontal W₁ W₂ t ω)^2 ∂P) / r^2 ≤ (C:ℝ)*(D:ℝ)*r^2 :=
    (div_le_iff₀ (by positivity)).2 (calc
      _ ≤ (C:ℝ)*((D:ℝ)*r^4) := up
      _ = _ := by ring)
  have bad : r^4 * (1/(4*r)) ≤ r^2 + (C:ℝ)*(D:ℝ)*r^2 := lower.trans (upper.trans (add_le_add_right up' _))
  have bad' : r^4 ≤ (r^2 + (C:ℝ)*(D:ℝ)*r^2)*(4*r) := by
    apply (div_le_iff₀ (by positivity : 0 < 4*r)).1
    simpa [div_eq_mul_inv] using bad
  have bad'' : r ≤ 4*(1+(C:ℝ)*(D:ℝ)) := by
    apply (le_of_mul_le_mul_right _ (by positivity : 0 < r^3))
    calc
      r*r^3 = r^4 := by ring
      _ ≤ (r^2 + (C:ℝ)*(D:ℝ)*r^2)*(4*r) := bad'
      _ = 4*(1+(C:ℝ)*(D:ℝ))*r^3 := by ring
  dsimp [r] at bad''
  nlinarith [mul_nonneg C.coe_nonneg D.coe_nonneg]
