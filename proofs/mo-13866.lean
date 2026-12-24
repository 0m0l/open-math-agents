import OMAStatements.S_mo_13866

open OMA.S_mo_13866 MeasureTheory ProbabilityTheory Filter
open scoped OMA.S_mo_13866 ENNReal

namespace OMA.P_mo_13866

universe u v

variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma cond_le [MeasurableSpace (E × F)] [BorelSpace (E × F)] :
    dualConditioning E F ≤ (inferInstance : MeasurableSpace (E × F)) := by
  rw [dualConditioning, MeasurableSpace.comap_iSup]
  apply iSup_le
  intro L
  rw [MeasurableSpace.comap_comp]
  exact (L.continuous.comp continuous_snd).measurable.comap_le

lemma cond_mem {s : Set (E × F)} (hs : MeasurableSet[dualConditioning E F] s)
    {p q : E × F} (h : p.2 = q.2) : p ∈ s ↔ q ∈ s := by
  obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  change p.2 ∈ t ↔ q.2 ∈ t
  rw [h]

set_option maxHeartbeats 2000000 in
lemma reg : BanachRegression.{u,v} := by
  intro E F _ _ _ _ _ _ m0 bm μ _ A hi h
  have hm : dualConditioning E F ≤ m0 := @cond_le E F _ _ _ _ m0 bm
  have hs : ‖signal A‖ ≤ max ‖A‖ 1 := by
    unfold signal
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def]
    calc
      _ ≤ max ‖A‖ 1 * 1 := mul_le_mul (max_le_max le_rfl ContinuousLinearMap.norm_id_le)
        (ContinuousLinearMap.norm_snd_le ℝ E F) (norm_nonneg _) (by positivity)
      _ = _ := mul_one _
  refine ⟨(regression A).opNorm_le_bound (by positivity) (fun L => ?_), fun L => ?_⟩
  · change ‖L.comp (signal A)‖ ≤ _
    exact (L.opNorm_comp_le _).trans (by rw [mul_comm]; gcongr)
  · let G := regression A L
    let D := L.comp (ContinuousLinearMap.inl ℝ E F)
    let N := D.comp (noise A)
    have hg : ∀ p, G p = L (A p.2, p.2) := fun _ => rfl
    refine ⟨?_, hg, ?_⟩
    · apply ContinuousLinearMap.ext
      intro p
      rfl
    have hG : StronglyMeasurable[dualConditioning E F] (G : E × F → ℝ) := by
      apply Measurable.stronglyMeasurable
      let K := L.comp (A.prod (ContinuousLinearMap.id ℝ F))
      change Measurable[dualConditioning E F] (K ∘ Prod.snd)
      rw [measurable_iff_comap_le, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (le_iSup (fun l : F →L[ℝ] ℝ =>
        (borel ℝ).comap l) K)
    have hGi : Integrable (G : E × F → ℝ) μ := G.integrable_comp hi
    have hNi : Integrable (N : E × F → ℝ) μ := N.integrable_comp hi
    have hsum : (L : E × F → ℝ) = (G : E × F → ℝ) + (N : E × F → ℝ) := by
      funext p
      change L p = L (A p.2, p.2) + L (p.1 - A p.2, 0)
      rw [← map_add]
      congr 1
      ext <;> simp
    have hN : μ[(N : E × F → ℝ) | dualConditioning E F] =ᵐ[μ] (0 : E × F → ℝ) := by
      rcases h with ⟨hind, hmean⟩ | href
      · have hnm : (borel E).comap (noise A) ≤ m0 := by
          rw [bm.measurable_eq]
          exact (noise A).continuous.borel_measurable.comap_le
        have hD : StronglyMeasurable[(borel E).comap (noise A)] (N : E × F → ℝ) :=
          (D.continuous.borel_measurable.comp (comap_measurable (noise A))).stronglyMeasurable
        refine (condExp_indep_eq (μ := μ) hnm hm hD hind).trans (Eventually.of_forall fun p => ?_)
        change (∫ x, D (noise A x) ∂μ) = 0
        have hnoise : Integrable (noise A : E × F → E) μ := (noise A).integrable_comp hi
        rw [D.integral_comp_comm hnoise, hmean, map_zero]
      · symm
        apply ae_eq_condExp_of_forall_setIntegral_eq hm hNi
        · intro s _ _
          exact (integrable_zero _ _ _).integrableOn
        · intro s hs _
          have hpre : (reflection A) ⁻¹' s = s := by
            ext p
            exact cond_mem hs (p := reflection A p) (q := p) (by simp [reflection, signal])
          have heq := setIntegral_map (μ := μ) (hm s hs) N.continuous.measurable.stronglyMeasurable.aestronglyMeasurable
            href.measurable.aemeasurable
          rw [href.map_eq, hpre] at heq
          have hneg : (fun x => N (reflection A x)) = fun x => - N x := by
            funext p
            change D (noise A (reflection A p)) = - D (noise A p)
            rw [← map_neg]
            congr 1
            simp [noise, reflection, signal]
            abel
          rw [hneg, integral_neg] at heq
          simp only [Pi.zero_apply, integral_zero]
          linarith
        · exact stronglyMeasurable_const.aestronglyMeasurable
    change μ[(L : E × F → ℝ) | dualConditioning E F] =ᵐ[μ] G
    refine (condExp_congr_ae (Eventually.of_forall (congrFun hsum))).trans ?_
    refine (condExp_add hGi hNi (dualConditioning E F)).trans ?_
    rw [condExp_of_stronglyMeasurable hm hG hGi]
    filter_upwards [hN] with x hx
    simp only [Pi.add_apply, hx, Pi.zero_apply, add_zero]

lemma counter : ∃ μ : Measure Space, IsProbabilityMeasure μ ∧
    (∀ L : Space →L[ℝ] ℝ, Integrable L μ) ∧
    ∀ t : LeftInterval, ¬ ∃ L : Space →L[ℝ] ℝ,
      μ[(evaluation t : Space → ℝ) | conditioning] =ᵐ[μ] L := by
  let b : Space := (ContinuousMap.const _ 1, 0)
  let c : ℝ≥0∞ := 2⁻¹
  let μ : Measure Space := c • Measure.dirac 0 + c • Measure.dirac b
  have hc : c ≠ 0 := by norm_num [c]
  have hct : c ≠ ∞ := by norm_num [c]
  have hprob : IsProbabilityMeasure μ := ⟨by simpa [μ, c] using ENNReal.inv_two_add_inv_two⟩
  letI := hprob
  have hint (f : Space → ℝ) : Integrable f μ :=
    integrable_add_measure.mpr ⟨(integrable_dirac (by simp)).smul_measure hct,
      (integrable_dirac (by simp)).smul_measure hct⟩
  have hi (f : Space → ℝ) : (∫ x, f x ∂μ) = c.toReal * f 0 + c.toReal * f b := by
    change (∫ x, f x ∂(c • Measure.dirac 0 + c • Measure.dirac b)) = _
    have h1 : Integrable f (c • Measure.dirac 0) := (integrable_dirac (by simp)).smul_measure hct
    have h2 : Integrable f (c • Measure.dirac b) := (integrable_dirac (by simp)).smul_measure hct
    rw [integral_add_measure h1 h2]
    simp [integral_smul_measure, smul_eq_mul]
  refine ⟨μ, hprob, fun L => hint L, fun t ⟨L, hL⟩ => ?_⟩
  let g := μ[(evaluation t : Space → ℝ) | conditioning]
  have h0 : g 0 = 0 := by
    change ∀ᵐ x ∂μ, g x = L x at hL
    have hh := (ae_add_measure_iff.mp hL).1
    rw [Measure.ae_ennreal_smul_measure_iff hc, ae_dirac_eq] at hh
    simpa using hh
  have hb : g b = 0 := by
    have hgm : Measurable[conditioning] g := stronglyMeasurable_condExp.measurable
    have hs := hgm (measurableSet_singleton (0 : ℝ))
    exact (cond_mem hs (p := b) (q := 0) rfl).mpr h0
  have heq : (∫ x, g x ∂μ) = ∫ x, evaluation t x ∂μ := integral_condExp cond_le
  rw [hi, hi, h0, hb] at heq
  have hval : evaluation t b = 1 := rfl
  rw [map_zero, hval] at heq
  norm_num [c] at heq

end OMA.P_mo_13866

theorem OMA.solution : type_of% @OMA.S_mo_13866.main := by
  exact ⟨OMA.P_mo_13866.reg, OMA.P_mo_13866.counter⟩
