import OMAStatements.S_mo_13866

namespace OMA.S_mo_13866

open MeasureTheory ProbabilityTheory
open scoped ENNReal

section Banach

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] in
private theorem dualConditioning_le : dualConditioning E F ≤ borel (E × F) := by
  have h : (⨆ L : F →L[ℝ] ℝ, MeasurableSpace.comap L (borel ℝ)) ≤ borel F := by
    refine iSup_le fun L => measurable_iff_comap_le.mp ?_
    exact L.continuous.borel_measurable
  exact (MeasurableSpace.comap_mono h).trans
    (measurable_iff_comap_le.mp continuous_snd.borel_measurable)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem dualConditioning_measurable (L : F →L[ℝ] ℝ) :
    @Measurable (E × F) ℝ (dualConditioning E F) (borel ℝ) (fun p => L p.2) := by
  apply measurable_iff_comap_le.mpr
  change MeasurableSpace.comap (L ∘ Prod.snd) (borel ℝ) ≤ dualConditioning E F
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono
    (le_iSup (fun g : F →L[ℝ] ℝ => MeasurableSpace.comap g (borel ℝ)) L)

private theorem regression_bound (A : F →L[ℝ] E) :
    ‖regression A‖ ≤ max ‖A‖ 1 := by
  have hsignal : ‖signal A‖ ≤ max ‖A‖ 1 := by
    refine (signal A).opNorm_le_bound (le_trans (by norm_num) (le_max_right _ _)) ?_
    intro p
    change ‖(A p.2, p.2)‖ ≤ max ‖A‖ 1 * ‖p‖
    apply (norm_prod_le_iff).2
    constructor
    · calc
        ‖A p.2‖ ≤ ‖A‖ * ‖p.2‖ := A.le_opNorm _
        _ ≤ max ‖A‖ 1 * ‖p‖ :=
          mul_le_mul (le_max_left _ _) (norm_snd_le p) (norm_nonneg _)
            (le_trans (norm_nonneg _) (le_max_left _ _))
    · calc
        ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
        _ = 1 * ‖p‖ := (one_mul _).symm
        _ ≤ max ‖A‖ 1 * ‖p‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  refine (regression A).opNorm_le_bound (le_trans (by norm_num) (le_max_right _ _)) ?_
  intro L
  change ‖L.comp (signal A)‖ ≤ max ‖A‖ 1 * ‖L‖
  calc
    ‖L.comp (signal A)‖ ≤ ‖L‖ * ‖signal A‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖L‖ * max ‖A‖ 1 := mul_le_mul_of_nonneg_left hsignal (norm_nonneg _)
    _ = max ‖A‖ 1 * ‖L‖ := mul_comm _ _

variable [MeasurableSpace (E × F)] {μ : Measure (E × F)}

omit [NormedSpace ℝ E] in
private theorem dualConditioning_le_measurable [BorelSpace (E × F)] :
    dualConditioning E F ≤ (inferInstance : MeasurableSpace (E × F)) :=
  dualConditioning_le.trans (le_of_eq BorelSpace.measurable_eq.symm)

private theorem conditional_noise_of_indep [BorelSpace (E × F)] [IsProbabilityMeasure μ]
    [CompleteSpace E] (A : F →L[ℝ] E)
    (hint : Integrable (id : E × F → E × F) μ)
    (hind : Indep ((borel E).comap (noise A)) (dualConditioning E F) μ)
    (hmean : (∫ p, noise A p ∂μ) = 0)
    (L : E →L[ℝ] ℝ) :
    μ[(L.comp (noise A) : E × F → ℝ) | dualConditioning E F] =ᵐ[μ] fun _ => 0 := by
  let r := L.comp (noise A)
  have hr_le_noise : (borel ℝ).comap r ≤ (borel E).comap (noise A) := by
    change (borel ℝ).comap (L ∘ noise A) ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono L.continuous.borel_measurable.comap_le
  have hmi : Indep ((borel ℝ).comap r) (dualConditioning E F) μ := by
    rw [Indep_iff] at hind ⊢
    exact fun s t hs ht => hind s t (hr_le_noise s hs) ht
  have hr_le : (borel ℝ).comap r ≤ (inferInstance : MeasurableSpace (E × F)) :=
    r.continuous.measurable.comap_le
  have hrsm : StronglyMeasurable[(borel ℝ).comap r] (r : E × F → ℝ) :=
    (measurable_iff_comap_le.mpr le_rfl :
      @Measurable (E × F) ℝ ((borel ℝ).comap r) (borel ℝ) r).stronglyMeasurable
  have hri : (∫ p, r p ∂μ) = 0 := by
    have hnoise : Integrable (noise A : E × F → E) μ := (noise A).integrable_comp hint
    calc
      (∫ p, r p ∂μ) = L (∫ p, noise A p ∂μ) := L.integral_comp_comm hnoise
      _ = 0 := by rw [hmean, map_zero]
  have hrc := condExp_indep_eq hr_le dualConditioning_le_measurable hrsm hmi
  change μ[(r : E × F → ℝ) | dualConditioning E F] =ᵐ[μ] fun _ => ∫ p, r p ∂μ at hrc
  rw [hri] at hrc
  exact hrc

private theorem conditional_noise_of_reflection [BorelSpace (E × F)] [IsProbabilityMeasure μ]
    (A : F →L[ℝ] E)
    (hint : Integrable (id : E × F → E × F) μ)
    (hsym : MeasurePreserving (reflection A) μ μ)
    (L : E →L[ℝ] ℝ) :
    μ[(L.comp (noise A) : E × F → ℝ) | dualConditioning E F] =ᵐ[μ] fun _ => 0 := by
  classical
  let r := L.comp (noise A)
  have hri : Integrable (r : E × F → ℝ) μ := r.integrable_comp hint
  refine (ae_eq_condExp_of_forall_setIntegral_eq dualConditioning_le_measurable hri
    (fun _ _ _ => (integrable_zero (E × F) ℝ μ).integrableOn) ?_
    stronglyMeasurable_const.aestronglyMeasurable).symm
  intro s hs _
  have hsBorel : MeasurableSet s := dualConditioning_le_measurable s hs
  change (∫ _ in s, (0 : ℝ) ∂μ) = _
  rw [integral_zero, ← integral_indicator hsBorel]
  have hcomp (p : E × F) :
      s.indicator (⇑r) (reflection A p) = -s.indicator (⇑r) p := by
    have hy : (reflection A p).2 = p.2 := by
      change p.2 + p.2 - p.2 = p.2
      abel
    have hx : noise A (reflection A p) = -noise A p := by
      change (A p.2 + A p.2 - p.1) - A (reflection A p).2 = -(p.1 - A p.2)
      rw [hy]
      abel
    have hrp : r (reflection A p) = -r p := by
      change L (noise A (reflection A p)) = -L (noise A p)
      rw [hx, map_neg]
    obtain ⟨u, _, rfl⟩ := hs
    simp only [Set.indicator, Set.mem_preimage, hy, hrp]
    split_ifs <;> simp
  have hmeas : AEStronglyMeasurable (s.indicator (⇑r)) (μ.map (reflection A)) := by
    rw [hsym.map_eq]
    exact (hri.indicator hsBorel).aestronglyMeasurable
  have h := integral_map hsym.measurable.aemeasurable hmeas
  rw [hsym.map_eq] at h
  simp only [hcomp, integral_neg] at h
  linarith

private theorem conditional_regression [BorelSpace (E × F)] [IsProbabilityMeasure μ]
    (A : F →L[ℝ] E)
    (hint : Integrable (id : E × F → E × F) μ)
    (hnoise : ∀ K : E →L[ℝ] ℝ,
      μ[(K.comp (noise A) : E × F → ℝ) | dualConditioning E F] =ᵐ[μ] fun _ => 0)
    (L : (E × F) →L[ℝ] ℝ) :
    μ[(L : E × F → ℝ) | dualConditioning E F] =ᵐ[μ] regression A L := by
  let first : E →L[ℝ] ℝ := L.comp (ContinuousLinearMap.inl ℝ E F)
  let r := first.comp (noise A)
  let g := regression A L
  have hrc : μ[(r : E × F → ℝ) | dualConditioning E F] =ᵐ[μ] fun _ => 0 := hnoise first
  have hgsm : StronglyMeasurable[dualConditioning E F] (g : E × F → ℝ) :=
    (dualConditioning_measurable (L.comp (A.prod (ContinuousLinearMap.id ℝ F)))).stronglyMeasurable
  have hgint : Integrable (g : E × F → ℝ) μ := g.integrable_comp hint
  have hgc : μ[(g : E × F → ℝ) | dualConditioning E F] = g :=
    condExp_of_stronglyMeasurable dualConditioning_le_measurable hgsm hgint
  have hsum : (L : E × F → ℝ) = (r : E × F → ℝ) + (g : E × F → ℝ) := by
    funext p
    change L p = L (p.1 - A p.2, 0) + L (A p.2, p.2)
    rw [← map_add]
    congr 1
    exact Prod.ext (by simp) (by simp)
  rw [hsum]
  filter_upwards [condExp_add (r.integrable_comp hint) hgint (dualConditioning E F), hrc]
    with p hp hr
  have hr' : μ[(r : E × F → ℝ) | dualConditioning E F] p = 0 := hr
  calc
    _ = μ[(r : E × F → ℝ) | dualConditioning E F] p +
        μ[(g : E × F → ℝ) | dualConditioning E F] p := hp
    _ = g p := by rw [hr', hgc, zero_add]

end Banach

private theorem banach_regression : BanachRegression := by
  intro E F _ _ _ _ _ _ _ _ μ _ A hint hmodel
  refine ⟨regression_bound A, fun L => ⟨?_, fun _ => rfl, ?_⟩⟩
  · apply ContinuousLinearMap.ext
    intro p
    rfl
  · refine conditional_regression A hint ?_ L
    rcases hmodel with ⟨hind, hmean⟩ | hsym
    · exact conditional_noise_of_indep A hint hind hmean
    · exact conditional_noise_of_reflection A hint hsym

private def point (x y : ℝ) : Space :=
  (ContinuousMap.const LeftInterval x, ContinuousMap.const RightInterval y)

/-- The two atoms with second coordinate zero have first coordinates whose mean is minus one. -/
private noncomputable def law : Measure Space :=
  (4 : ℝ≥0∞)⁻¹ • (Measure.dirac (point 1 (-1)) + Measure.dirac (point 1 1) +
    Measure.dirac (point (-3) 0) + Measure.dirac (point 1 0))

private theorem probability : IsProbabilityMeasure law := by
  constructor
  simp only [law, Measure.smul_apply, Measure.add_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul]
  have h : (1 : ℝ≥0∞) + 1 + 1 + 1 = 4 := by norm_num
  rw [h]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

private theorem integrable_law (f : Space → ℝ) : Integrable f law := by
  have atom (p : Space) : Integrable f (Measure.dirac p) := integrable_dirac (by simp)
  unfold law
  refine Integrable.smul_measure ?_ (by simp)
  exact (((atom _).add_measure (atom _)).add_measure (atom _)).add_measure (atom _)

private theorem integral_law (f : Space → ℝ) :
    (∫ p, f p ∂law) = ((4 : ℝ≥0∞)⁻¹).toReal •
      (f (point 1 (-1)) + f (point 1 1) + f (point (-3) 0) + f (point 1 0)) := by
  have atom (p : Space) : Integrable f (Measure.dirac p) := integrable_dirac (by simp)
  rw [law, integral_smul_measure,
    integral_add_measure (((atom _).add_measure (atom _)).add_measure (atom _)) (atom _),
    integral_add_measure ((atom _).add_measure (atom _)) (atom _),
    integral_add_measure (atom _) (atom _)]
  simp only [integral_dirac]

private noncomputable def rightEval : RightSpace →L[ℝ] ℝ :=
  ContinuousMap.evalCLM ℝ ⟨2, by norm_num⟩

private noncomputable def conditionalValue (p : Space) : ℝ :=
  2 * (rightEval p.2) ^ 2 - 1

private theorem conditioning_le : conditioning ≤ borel Space := dualConditioning_le

private theorem conditionalValue_measurable : StronglyMeasurable[conditioning] conditionalValue := by
  have he := dualConditioning_measurable (E := LeftSpace) rightEval
  exact ((measurable_const.mul (he.pow_const 2)).sub measurable_const).stronglyMeasurable

private theorem conditional_evaluation (t : LeftInterval) :
    law[(evaluation t : Space → ℝ) | conditioning] =ᵐ[law] conditionalValue := by
  classical
  let : IsProbabilityMeasure law := probability
  refine (ae_eq_condExp_of_forall_setIntegral_eq conditioning_le (integrable_law _)
    (fun s _ _ => (integrable_law conditionalValue).integrableOn)
    ?_ conditionalValue_measurable.aestronglyMeasurable).symm
  intro s hs _
  obtain ⟨u, hu, rfl⟩ := hs
  have hsBorel : MeasurableSet (Prod.snd ⁻¹' u : Set Space) :=
    conditioning_le _ ⟨u, hu, rfl⟩
  rw [← integral_indicator hsBorel, ← integral_indicator hsBorel, integral_law, integral_law]
  simp only [Set.indicator, Set.mem_preimage]
  change ((4 : ℝ≥0∞)⁻¹).toReal •
      ((if ContinuousMap.const RightInterval (-1) ∈ u then (2 * (-1 : ℝ)^2 - 1) else 0) +
       (if ContinuousMap.const RightInterval 1 ∈ u then (2 * (1 : ℝ)^2 - 1) else 0) +
       (if ContinuousMap.const RightInterval 0 ∈ u then (2 * (0 : ℝ)^2 - 1) else 0) +
       (if ContinuousMap.const RightInterval 0 ∈ u then (2 * (0 : ℝ)^2 - 1) else 0)) =
    ((4 : ℝ≥0∞)⁻¹).toReal •
      ((if ContinuousMap.const RightInterval (-1) ∈ u then (1 : ℝ) else 0) +
       (if ContinuousMap.const RightInterval 1 ∈ u then 1 else 0) +
       (if ContinuousMap.const RightInterval 0 ∈ u then -3 else 0) +
       (if ContinuousMap.const RightInterval 0 ∈ u then 1 else 0))
  split_ifs <;> norm_num

private theorem no_linear_representative (t : LeftInterval) :
    ¬ ∃ L : Space →L[ℝ] ℝ, law[(evaluation t : Space → ℝ) | conditioning] =ᵐ[law] L := by
  rintro ⟨L, hL⟩
  have he : ∀ᵐ p ∂law, conditionalValue p = L p := (conditional_evaluation t).symm.trans hL
  rw [law, Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr (by simp))] at he
  simp only [ae_add_measure_iff, ae_dirac_eq, Filter.eventually_pure] at he
  obtain ⟨⟨⟨ha, hb⟩, _⟩, hd⟩ := he
  change 2 * (-1 : ℝ)^2 - 1 = L (point 1 (-1)) at ha
  change 2 * (1 : ℝ)^2 - 1 = L (point 1 1) at hb
  change 2 * (0 : ℝ)^2 - 1 = L (point 1 0) at hd
  have hsum : point 1 (-1) + point 1 1 = point 1 0 + point 1 0 := by
    apply Prod.ext <;> ext x <;> norm_num [point]
  have h := congrArg L hsum
  rw [map_add, map_add, ← ha, ← hb, ← hd] at h
  norm_num at h

end OMA.S_mo_13866

open OMA.S_mo_13866

theorem OMA.solution : type_of% @OMA.S_mo_13866.main := by
  exact ⟨banach_regression, law, probability, fun L => integrable_law L, no_linear_representative⟩
