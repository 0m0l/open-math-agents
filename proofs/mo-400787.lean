import OMAStatements.S_mo_400787
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped Topology ENNReal NNReal ContDiff Distributions
open OMA.S_mo_400787

noncomputable section

private theorem measurable_mixture {E : Type*} [MeasurableSpace E] (μ : Measure E) [SFinite μ]
    (p : E × E → ℝ≥0∞) (hp : Measurable p) : Measurable (mixtureDensity μ p) := by
  exact hp.lintegral_prod_left'

private theorem invariant_mixture {E : Type*} [MeasurableSpace E] (μ ν : Measure E)
    [SFinite μ] [SFinite ν] (K : Kernel E E)
    (p : E × E → ℝ≥0∞) (hp : Measurable p)
    (hRow : ∀ x, K x = ν.withDensity (fun y => p (x, y))) (hInvariance : (K ∘ₘ μ) = μ) :
    μ = ν.withDensity (mixtureDensity μ p) := by
  ext A hA
  rw [withDensity_apply _ hA]
  calc
    μ A = (K ∘ₘ μ) A := congrArg (fun m : Measure E => m A) hInvariance.symm
    _ = ∫⁻ x, K x A ∂μ := Measure.bind_apply hA K.measurable.aemeasurable
    _ = ∫⁻ x, (∫⁻ y in A, p (x, y) ∂ν) ∂μ := by simp_rw [hRow, withDensity_apply _ hA]
    _ = _ := lintegral_lintegral_swap (μ := μ) (ν := ν.restrict A)
      (f := fun x y => p (x, y)) hp.aemeasurable

private theorem invariant_mixture_finite_ae {E : Type*} [MeasurableSpace E] (μ ν : Measure E)
    [IsFiniteMeasure μ] [SFinite ν] (K : Kernel E E)
    (p : E × E → ℝ≥0∞) (hp : Measurable p)
    (hRow : ∀ x, K x = ν.withDensity (fun y => p (x, y))) (hInvariance : (K ∘ₘ μ) = μ) :
    ∀ᵐ y ∂ν, mixtureDensity μ p y < (⊤ : ℝ≥0∞) := by
  have hMeasure := invariant_mixture μ ν K p hp hRow hInvariance
  apply ae_lt_top (measurable_mixture μ p hp)
  have hMass : μ univ = (ν.withDensity (mixtureDensity μ p)) univ :=
    congrArg (fun m : Measure E => m univ) hMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hMass
  rw [← hMass]
  exact measure_ne_top _ _

private theorem mixture_lower_semicontinuous {E : Type*} [TopologicalSpace E] [FirstCountableTopology E]
    [MeasurableSpace E] (μ : Measure E) (p : E × E → ℝ≥0∞) (hp : Measurable p)
    (hRows : ∀ x, LowerSemicontinuous (fun y => p (x, y))) :
    LowerSemicontinuous (mixtureDensity μ p) := by
  apply lowerSemicontinuous_iff_le_liminf.2
  intro y
  calc
    mixtureDensity μ p y ≤ ∫⁻ x, liminf (fun z => p (x, z)) (𝓝 y) ∂μ :=
      lintegral_mono (fun x => (hRows x).le_liminf y)
    _ ≤ _ := lintegral_liminf_le (u := 𝓝 y) (f := fun z x => p (x, z))
      (fun z => hp.comp (measurable_id.prodMk measurable_const))

private theorem mixture_pointwise_below_continuous_version {E : Type*} [TopologicalSpace E]
    [FirstCountableTopology E] [MeasurableSpace E] (μ ν : Measure E) [Measure.IsOpenPosMeasure ν]
    (p : E × E → ℝ≥0∞) (hp : Measurable p)
    (hRows : ∀ x, LowerSemicontinuous (fun y => p (x, y)))
    (g : E → ℝ) (hg : Continuous g)
    (hEq : mixtureDensity μ p =ᵐ[ν] fun y => ENNReal.ofReal (g y)) :
    ∀ y, mixtureDensity μ p y ≤ ENNReal.ofReal (g y) := by
  have hLSC := mixture_lower_semicontinuous μ p hp hRows
  intro y
  by_contra! hBad
  obtain ⟨a, haG, haF⟩ := exists_between hBad
  let U : Set E := {x | ENNReal.ofReal (g x) < a} ∩ {x | a < mixtureDensity μ p x}
  have hU : IsOpen U :=
    (isOpen_lt (ENNReal.continuous_ofReal.comp hg) continuous_const).inter
      (lowerSemicontinuous_iff_isOpen_preimage.1 hLSC a)
  have hNull : ν U = 0 := by
    apply measure_mono_null _ (ae_iff.1 hEq)
    intro x hx
    change ¬ mixtureDensity μ p x = ENNReal.ofReal (g x)
    exact (hx.1.trans hx.2).ne'
  exact (hU.measure_pos ν ⟨y, haG, haF⟩).ne' hNull

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasurableSpace E] [BorelSpace E]

private theorem measure_pairing_apply (μ : Measure E) [IsFiniteMeasure μ] (f : SmoothTest E) :
    measurePairing μ f = ∫ x, f x ∂μ := by
  unfold measurePairing
  rw [TestFunction.integralAgainstBilinCLM_eq_integral
    ((integrable_const (1 : ℝ)).locallyIntegrable.locallyIntegrableOn _)]
  simp

private theorem stationary_test_annihilation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (μ : Measure E) [IsFiniteMeasure μ] (X : ℝ × Ω → E) (hX : Measurable X)
    (hLaw : ∀ t : ℝ, 0 ≤ t → P.map (fun w => X (t, w)) = μ)
    (L : SmoothTest E →L[ℝ] SmoothTest E)
    (hDynkin : ∀ f : SmoothTest E,
      (∫ w, f (X (1, w)) ∂P) - (∫ w, f (X (0, w)) ∂P) =
        ∫ t in Ioc (0 : ℝ) 1, ∫ w, L f (X (t, w)) ∂P) :
    (measurePairing μ).comp L = 0 := by
  have hMarginal (t : ℝ) (ht : 0 ≤ t) (f : SmoothTest E) :
      (∫ w, f (X (t, w)) ∂P) = ∫ x, f x ∂μ := by
    rw [← hLaw t ht]
    exact (integral_map_of_stronglyMeasurable (hX.comp (measurable_const.prodMk measurable_id))
      f.stronglyMeasurable).symm
  ext f
  change measurePairing μ (L f) = 0
  rw [measure_pairing_apply]
  have h := hDynkin f
  rw [hMarginal 1 zero_le_one, hMarginal 0 le_rfl, sub_self] at h
  have hTime : (∫ t in Ioc (0 : ℝ) 1, ∫ w, L f (X (t, w)) ∂P) =
      ∫ t in Ioc (0 : ℝ) 1, (∫ x, L f x ∂μ) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact hMarginal t ht.1.le (L f)
  rw [hTime, setIntegral_const] at h
  simpa [Measure.real, Real.volume_Ioc] using h.symm

private theorem smooth_density_of_regular_pairing [FiniteDimensional ℝ E]
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (f : E → ℝ≥0∞) (hf : Measurable f) (hμ : μ = ν.withDensity f)
    (L : SmoothTest E →L[ℝ] SmoothTest E) (hStat : (measurePairing μ).comp L = 0)
    (hRegular : ∀ T : SmoothTest E →L[ℝ] ℝ, T.comp L = 0 →
      ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ ∀ φ : SmoothTest E, T φ = ∫ x, φ x * g x ∂ν) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧
      f =ᵐ[ν] (fun x => ENNReal.ofReal (g x)) ∧ (∀ᵐ x ∂ν, 0 ≤ g x) ∧
      μ = ν.withDensity (fun x => ENNReal.ofReal (g x)) := by
  obtain ⟨g, hg, hEq⟩ := hRegular (measurePairing μ) hStat
  have hMass : (∫⁻ x, f x ∂ν) = μ univ := by
    have h := congrArg (fun m : Measure E => m univ) hμ.symm
    change (ν.withDensity f) univ = μ univ at h
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  have hMassFinite : (∫⁻ x, f x ∂ν) ≠ (⊤ : ℝ≥0∞) := hMass.trans_ne (measure_ne_top _ _)
  have hfFinite : ∀ᵐ x ∂ν, f x < (⊤ : ℝ≥0∞) := ae_lt_top hf hMassFinite
  have hfI : Integrable (fun x => (f x).toReal) ν :=
    integrable_toReal_of_lintegral_ne_top hf.aemeasurable hMassFinite
  have hAE : ∀ᵐ x ∂ν, (f x).toReal = g x := by
    apply ae_eq_of_integral_contDiff_smul_eq hfI.locallyIntegrable hg.continuous.locallyIntegrable
    intro ψ hψ hψSupport
    let φ : SmoothTest E := ⟨ψ, hψ, hψSupport, subset_univ _⟩
    have hEq' : (∫ x, φ x ∂μ) = ∫ x, φ x * g x ∂ν := by
      rw [← measure_pairing_apply μ φ]
      exact hEq φ
    rw [hμ, integral_withDensity_eq_integral_toReal_smul hf hfFinite φ] at hEq'
    simpa only [smul_eq_mul, φ, TestFunction.coe_mk, mul_comm] using hEq'
  have hDensity : f =ᵐ[ν] (fun x => ENNReal.ofReal (g x)) := by
    filter_upwards [hAE, hfFinite] with x hx hFin
    rw [← hx, ENNReal.ofReal_toReal hFin.ne]
  have hgPos : ∀ᵐ x ∂ν, 0 ≤ g x := by
    filter_upwards [hAE] with x hx
    rw [← hx]
    exact ENNReal.toReal_nonneg
  exact ⟨g, hg, hDensity, hgPos, hμ.trans (withDensity_congr_ae hDensity)⟩


private theorem stationary_smooth_density [FiniteDimensional ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (μ ν : Measure E) [IsFiniteMeasure μ] [SFinite ν] [IsLocallyFiniteMeasure ν]
    [Measure.IsOpenPosMeasure ν]
    (X : ℝ × Ω → E) (hX : Measurable X)
    (hLaw : ∀ t : ℝ, 0 ≤ t → P.map (fun w => X (t, w)) = μ)
    (K : Kernel E E) (p : E × E → ℝ≥0∞) (hp : Measurable p)
    (hRows : ∀ x, K x = ν.withDensity (fun y => p (x, y)))
    (hInvariance : (K ∘ₘ μ) = μ)
    (hLSC : ∀ x, LowerSemicontinuous (fun y => p (x, y)))
    (L : SmoothTest E →L[ℝ] SmoothTest E)
    (hDynkin : ∀ f : SmoothTest E,
      (∫ w, f (X (1, w)) ∂P) - (∫ w, f (X (0, w)) ∂P) =
        ∫ t in Ioc (0 : ℝ) 1, ∫ w, L f (X (t, w)) ∂P)
    (hRegular : ∀ T : SmoothTest E →L[ℝ] ℝ, T.comp L = 0 →
      ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ ∀ φ : SmoothTest E, T φ = ∫ x, φ x * g x ∂ν) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, 0 ≤ g x) ∧
      μ = ν.withDensity (fun x => ENNReal.ofReal (g x)) ∧
      ∀ y, mixtureDensity μ p y ≤ ENNReal.ofReal (g y) := by
  have hDensity := invariant_mixture μ ν K p hp hRows hInvariance
  have hTest := stationary_test_annihilation P μ X hX hLaw L hDynkin
  obtain ⟨g, hg, hAE, hNonneg, hMeasure⟩ := smooth_density_of_regular_pairing μ ν _
    (measurable_mixture μ p hp) hDensity L hTest hRegular
  have hgNonneg (x : E) : 0 ≤ g x := by
    have hd := ν.dense_of_ae hNonneg
    have hClosed : IsClosed {y | 0 ≤ g y} := isClosed_le continuous_const hg.continuous
    exact closure_minimal (subset_rfl : {y | 0 ≤ g y} ⊆ _) hClosed (hd x)
  exact ⟨g, hg, hgNonneg, hMeasure, mixture_pointwise_below_continuous_version μ ν p hp hLSC
    g hg.continuous hAE⟩

end

private theorem narrow_smooth (n : ℕ) : ContDiff ℝ ∞ (narrowGaussian n) := by
  unfold narrowGaussian gaussianPDFReal
  fun_prop

private theorem scale_positive (n : ℕ) : 0 < mixtureScale n := by
  unfold mixtureScale
  positivity

private theorem variance_ne_zero (n : ℕ) : mixtureVariance n ≠ 0 := by
  intro h
  have hV : (mixtureVariance n : ℝ) = mixtureScale n ^ 2 :=
    Real.coe_toNNReal _ (sq_nonneg _)
  rw [h, NNReal.coe_zero] at hV
  exact (pow_pos (scale_positive n) 2).ne' hV.symm

private theorem weight_mass : (∑' n : ℕ, ENNReal.ofReal (mixtureWeight n)) = 1 := by
  have hSum : Summable mixtureWeight := by
    unfold mixtureWeight
    simp only [pow_succ]
    exact (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)).mul_right _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by unfold mixtureWeight; positivity) hSum]
  simp only [mixtureWeight, pow_succ, tsum_mul_right, tsum_geometric_two]
  norm_num

private theorem narrow_component_measurable (n : ℕ) :
    Measurable (fun y => ENNReal.ofReal (mixtureWeight n * narrowGaussian n y)) :=
  (measurable_const.mul (narrow_smooth n).continuous.measurable).ennreal_ofReal

private theorem narrow_mix_measurable : Measurable narrowMixDensity :=
  Measurable.tsum narrow_component_measurable

private theorem narrow_mix_mass : narrowMixture univ = 1 := by
  unfold narrowMixture
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  unfold narrowMixDensity
  rw [lintegral_tsum fun n => (narrow_component_measurable n).aemeasurable]
  have hEach (n : ℕ) :
      (∫⁻ y, ENNReal.ofReal (mixtureWeight n * narrowGaussian n y)) =
        ENNReal.ofReal (mixtureWeight n) := by
    simp_rw [ENNReal.ofReal_mul (show 0 ≤ mixtureWeight n by unfold mixtureWeight; positivity)]
    unfold narrowGaussian
    rw [lintegral_const_mul _ (measurable_gaussianPDFReal _ _).ennreal_ofReal,
      lintegral_gaussianPDFReal_eq_one _ (variance_ne_zero n), mul_one]
  simp_rw [hEach, weight_mass]

private theorem narrow_peak (n : ℕ) :
    mixtureWeight n * narrowGaussian n 0 = (2 : ℝ) ^ n / (2 * Real.sqrt (2 * Real.pi)) := by
  have hV : (mixtureVariance n : ℝ) = mixtureScale n ^ 2 :=
    Real.coe_toNNReal _ (sq_nonneg _)
  have hπ : 0 < 2 * Real.pi := by positivity
  have hRatio : mixtureWeight n / mixtureScale n = (2 : ℝ) ^ n / 2 := by
    unfold mixtureWeight mixtureScale
    rw [pow_succ]
    calc
      _ = (((1 / 2 : ℝ) ^ n) / ((1 / 4 : ℝ) ^ n)) * (1 / 2) := by simp only [div_eq_mul_inv]; ring
      _ = _ := by rw [← div_pow]; norm_num [div_eq_mul_inv]
  unfold narrowGaussian gaussianPDFReal
  rw [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one,
    hV, Real.sqrt_mul hπ.le, Real.sqrt_sq (scale_positive n).le, mul_inv_rev]
  calc
    _ = (mixtureWeight n / mixtureScale n) / Real.sqrt (2 * Real.pi) := by simp [div_eq_mul_inv, mul_assoc]
    _ = _ := by rw [hRatio]; ring

private theorem arbitrarily_high_peak (C : ℝ) : ∃ n : ℕ, C < mixtureWeight n * narrowGaussian n 0 := by
  have hP : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨n, hn⟩ := eventually_atTop.1
    (hP.eventually (eventually_gt_atTop (C * (2 * Real.sqrt (2 * Real.pi)))))
  refine ⟨n, ?_⟩
  rw [narrow_peak]
  exact (lt_div_iff₀ (by positivity)).2 (hn n le_rfl)

private theorem narrow_mix_infinite_at_zero : narrowMixDensity 0 = (⊤ : ℝ≥0∞) := by
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro K
  obtain ⟨n, hn⟩ := arbitrarily_high_peak (K : ℝ)
  calc
    (K : ℝ≥0∞) = ENNReal.ofReal (K : ℝ) := ENNReal.ofReal_coe_nnreal.symm
    _ ≤ ENNReal.ofReal (mixtureWeight n * narrowGaussian n 0) := ENNReal.ofReal_le_ofReal hn.le
    _ ≤ narrowMixDensity 0 := ENNReal.le_tsum n

private theorem narrow_mix_no_continuous_density :
    ¬ ∃ g : ℝ → ℝ, Continuous g ∧ narrowMixture = volume.withDensity (fun y => ENNReal.ofReal (g y)) := by
  rintro ⟨g, hg, hEq⟩
  let C := max 0 (g 0) + 1
  have hC : 0 ≤ C := by unfold C; positivity
  obtain ⟨n, hn⟩ := arbitrarily_high_peak (C + 1)
  let U : Set ℝ := Ioo (-1 : ℝ) 1 ∩ {y | g y < C} ∩ {y | C + 1 < mixtureWeight n * narrowGaussian n y}
  have hU : IsOpen U :=
    (isOpen_Ioo.inter (isOpen_lt hg continuous_const)).inter
      (isOpen_lt continuous_const (continuous_const.mul (narrow_smooth n).continuous))
  have hU₀ : 0 ∈ U := by
    refine ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, hn⟩
    change g 0 < C
    unfold C
    exact (le_max_right 0 (g 0)).trans_lt (lt_add_one _)
  have hV : 0 < volume U := hU.measure_pos volume ⟨0, hU₀⟩
  have hVF : volume U ≠ (⊤ : ℝ≥0∞) := by
    apply ne_top_of_le_ne_top _ (measure_mono (show U ⊆ Ioo (-1 : ℝ) 1 from fun _ hy => hy.1.1))
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have hNlo : ENNReal.ofReal (C + 1) * volume U ≤ narrowMixture U := by
    unfold narrowMixture
    rw [withDensity_apply _ hU.measurableSet, ← Measure.restrict_apply_univ,
      ← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) hU.measurableSet] with y hy
    exact (ENNReal.ofReal_le_ofReal hy.2.le).trans (ENNReal.le_tsum n)
  have hNhi : narrowMixture U ≤ ENNReal.ofReal C * volume U := by
    rw [hEq, withDensity_apply _ hU.measurableSet, ← Measure.restrict_apply_univ,
      ← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) hU.measurableSet] with y hy
    exact ENNReal.ofReal_le_ofReal hy.1.2.le
  have hBad := (ENNReal.mul_le_mul_iff_left hV.ne' hVF).1 (hNlo.trans hNhi)
  apply (not_le_of_gt (lt_add_one C))
  simpa only [ENNReal.ofReal_le_ofReal_iff hC] using hBad

theorem OMA.solution : type_of% @OMA.S_mo_400787.main := by
  refine ⟨?_, @stationary_test_annihilation, @stationary_smooth_density, narrow_smooth,
    narrow_mix_mass, narrow_mix_infinite_at_zero, narrow_mix_no_continuous_density⟩
  intro X _ μ ν _ _ K p hp hRows hInv
  exact ⟨invariant_mixture μ ν K p hp hRows hInv,
    invariant_mixture_finite_ae μ ν K p hp hRows hInv⟩

end
