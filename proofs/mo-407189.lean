import OMAStatements.S_mo_407189

namespace OMA.S_mo_407189

open MeasureTheory Filter Set Metric InnerProductSpace
open scoped Topology ENNReal

private lemma denominator_pos {r : ℝ} (hr : r ∈ Ioo 0 1) (d : ℝ) :
    0 < (1 - r) ^ 2 + r * d ^ 2 :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr hr.2)) (mul_nonneg hr.1.le (sq_nonneg _))

private lemma radial_continuous {r : ℝ} (hr : r ∈ Ioo 0 1) : Continuous (radialKernel r) := by
  unfold radialKernel
  exact continuous_const.div (by fun_prop) (fun d => (denominator_pos hr d).ne')

private lemma radial_nonneg {r : ℝ} (hr : r ∈ Ioo 0 1) (d : ℝ) : 0 ≤ radialKernel r d := by
  unfold radialKernel
  exact div_nonneg (by nlinarith [mul_nonneg hr.1.le (sub_nonneg.mpr hr.2.le)]) (denominator_pos hr d).le

private lemma radial_decreasing {r : ℝ} (hr : r ∈ Ioo 0 1) :
    StrictAntiOn (radialKernel r) (Ici 0) := by
  intro a ha b hb hab
  change 0 ≤ a at ha
  change 0 ≤ b at hb
  unfold radialKernel
  refine div_lt_div_of_pos_left ?_ (denominator_pos hr a) ?_
  · nlinarith [mul_pos hr.1 (sub_pos.mpr hr.2)]
  · have h : a ^ 2 < b ^ 2 := by nlinarith
    exact add_lt_add_right (mul_lt_mul_of_pos_left h hr.1) _

private lemma radial_bound {r : ℝ} (hr : r ∈ Ioo 0 1) {d : ℝ} (hd : 0 ≤ d) :
    radialKernel r d ≤ radialKernel r 0 :=
  (radial_decreasing hr).antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hd) hd

private lemma kernel_continuous {r : ℝ} (hr : r ∈ Ioo 0 1) (p : ℂ) :
    Continuous (kernel r p) :=
  (radial_continuous hr).comp (continuous_id.dist continuous_const)

private lemma kernel_integrable (μ : Measure ℂ) [IsFiniteMeasure μ] {r : ℝ}
    (hr : r ∈ Ioo 0 1) (p : ℂ) : Integrable (kernel r p) μ := by
  refine Integrable.of_bound (kernel_continuous hr p).aestronglyMeasurable (radialKernel r 0)
    (Eventually.of_forall fun z => ?_)
  exact (Real.norm_of_nonneg (radial_nonneg hr _)).trans_le (radial_bound hr dist_nonneg)

private noncomputable def truncated (r : ℝ) (p : ℂ) (δ : ℝ) (z : ℂ) : ℝ :=
  max (kernel r p z - radialKernel r δ) 0

private lemma truncated_nonneg (r : ℝ) (p : ℂ) (δ : ℝ) (z : ℂ) :
    0 ≤ truncated r p δ z := le_max_right ..

private lemma truncated_le_kernel {r : ℝ} (hr : r ∈ Ioo 0 1) (p : ℂ) (δ : ℝ) (z : ℂ) :
    truncated r p δ z ≤ kernel r p z :=
  max_le (sub_le_self _ (radial_nonneg hr δ)) (radial_nonneg hr _)

private lemma truncated_integrable (μ : Measure ℂ) [IsFiniteMeasure μ] {r : ℝ}
    (hr : r ∈ Ioo 0 1) (p : ℂ) (δ : ℝ) : Integrable (truncated r p δ) μ := by
  have hc : Continuous (truncated r p δ) := by
    unfold truncated
    exact ((kernel_continuous hr p).sub continuous_const).max continuous_const
  refine Integrable.of_bound hc.aestronglyMeasurable (radialKernel r 0) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (truncated_nonneg r p δ z)]
  exact (truncated_le_kernel hr p δ z).trans (radial_bound hr dist_nonneg)

private lemma truncated_error (μ : Measure ℂ) [IsFiniteMeasure μ] {r : ℝ}
    (hr : r ∈ Ioo 0 1) (p : ℂ) (δ : ℝ) :
    (∫ z, kernel r p z ∂μ) ≤ (∫ z, truncated r p δ z ∂μ) + radialKernel r δ * μ.real univ := by
  have hi := truncated_integrable μ hr p δ
  have h := integral_mono (kernel_integrable μ hr p) (hi.add (integrable_const (radialKernel r δ)))
    (fun z => show kernel r p z ≤ truncated r p δ z + radialKernel r δ by
      have : kernel r p z - radialKernel r δ ≤ truncated r p δ z := le_max_left ..
      linarith)
  simp only [Pi.add_apply] at h
  rwa [integral_add hi (integrable_const _), integral_const, smul_eq_mul, mul_comm (μ.real univ)] at h

private lemma truncated_superlevel {r δ t : ℝ} (hr : r ∈ Ioo 0 1) (hδ : 0 < δ)
    (p : ℂ) (ht : 0 < t) (hne : t ≠ radialKernel r 0 - radialKernel r δ) :
    {z | t ≤ truncated r p δ z} = ∅ ∨
      ∃ d ∈ Ioo 0 δ, {z | t ≤ truncated r p δ z} = closedBall p d := by
  by_cases h : t < radialKernel r 0 - radialKernel r δ
  · right
    have hh : t + radialKernel r δ ∈ Icc (radialKernel r δ) (radialKernel r 0) :=
      ⟨by linarith, by linarith⟩
    obtain ⟨d, hd, hval⟩ := (intermediate_value_Icc' hδ.le (radial_continuous hr).continuousOn) hh
    have hd₀ : 0 < d := by
      refine lt_of_le_of_ne hd.1 ?_
      intro he
      rw [← he] at hval
      linarith
    have hdδ : d < δ := by
      refine lt_of_le_of_ne hd.2 ?_
      intro he
      rw [he] at hval
      linarith
    refine ⟨d, ⟨hd₀, hdδ⟩, ?_⟩
    ext z
    simp only [mem_ofPred_eq, truncated, le_max_iff, not_le_of_gt ht, or_false, mem_closedBall]
    change t ≤ radialKernel r (dist z p) - radialKernel r δ ↔ dist z p ≤ d
    rw [le_sub_iff_add_le, ← hval]
    exact (radial_decreasing hr).le_iff_ge (mem_Ici.mpr hd₀.le) (mem_Ici.mpr dist_nonneg)
  · left
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hlt : radialKernel r 0 - radialKernel r δ < t := lt_of_le_of_ne (le_of_not_gt h) hne.symm
    change t ≤ max (kernel r p z - radialKernel r δ) 0 at hz
    have hle : kernel r p z ≤ radialKernel r 0 := radial_bound hr dist_nonneg
    rcases le_max_iff.mp hz with hz | hz <;> linarith

private lemma measure_superlevels_integrable (μ : Measure ℂ) [IsFiniteMeasure μ]
    (F : ℂ → ℝ) (M : ℝ) :
    Integrable (fun t => μ.real {z | t ≤ F z}) (volume.restrict (Ioc (0 : ℝ) M)) := by
  letI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) M)) := ⟨by simp [Real.volume_Ioc]⟩
  have ha : Antitone (fun t => μ {z | t ≤ F z}) := fun t u hu =>
    measure_mono (fun _ h => hu.trans h)
  have hm : Measurable (fun t => μ.real {z | t ≤ F z}) := ha.measurable.ennreal_toReal
  exact Integrable.of_bound hm.aestronglyMeasurable (μ.real univ) (Eventually.of_forall fun t => by
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_mono (subset_univ _))

private lemma truncated_compare (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {r δ c : ℝ} (hr : r ∈ Ioo 0 1) (hδ : 0 < δ) (_hc : 0 ≤ c) (p : ℂ)
    (h : ∀ d ∈ Ioo 0 δ, μ.real (closedBall p d) ≤ c * ν.real (closedBall p d)) :
    (∫ z, truncated r p δ z ∂μ) ≤ c * ∫ z, truncated r p δ z ∂ν := by
  let M := radialKernel r 0
  have hb (z : ℂ) : truncated r p δ z ≤ M :=
    (truncated_le_kernel hr _ _ _).trans (radial_bound hr dist_nonneg)
  have hi (ρ : Measure ℂ) [IsFiniteMeasure ρ] :=
    (truncated_integrable ρ hr p δ).integral_eq_integral_Ioc_meas_le
      (Eventually.of_forall (truncated_nonneg r p δ)) (Eventually.of_forall hb)
  rw [hi μ, hi ν, ← integral_const_mul]
  refine integral_mono_ae (measure_superlevels_integrable μ _ M)
    ((measure_superlevels_integrable ν _ M).const_mul c) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := M)),
    (volume.restrict (Ioc (0 : ℝ) M)).ae_ne (radialKernel r 0 - radialKernel r δ)] with t ht hne
  rcases truncated_superlevel hr hδ p ht.1 hne with he | ⟨d, hd, he⟩
  · rw [he]
    simp
  · rw [he]
    exact h d hd

private noncomputable def arclength : Measure ℂ :=
  (volume.restrict (Ioc 0 (2 * Real.pi))).map (circleMap 0 1)

private instance arclengthFinite : IsFiniteMeasure arclength := by
  letI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  unfold arclength
  infer_instance

private lemma arclength_supported : arclength (sphere (0 : ℂ) 1)ᶜ = 0 := by
  rw [arclength, Measure.map_apply (continuous_circleMap 0 1).measurable isClosed_sphere.measurableSet.compl]
  have h : (circleMap 0 1) ⁻¹' (sphere (0 : ℂ) 1)ᶜ = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t ht
    exact ht (circleMap_mem_sphere 0 (by norm_num) t)
  rw [h, measure_empty]

private lemma kernel_eq_poisson {r : ℝ} (hr : r ∈ Ioo 0 1) {p z : ℂ}
    (hp : p ∈ sphere (0 : ℂ) 1) (hz : z ∈ sphere (0 : ℂ) 1) :
    kernel r p z = poissonKernel 0 ((r : ℂ) * p) z := by
  have hp' : ‖p‖ = 1 := by simpa [mem_sphere, dist_eq_norm] using hp
  have hz' : ‖z‖ = 1 := by simpa [mem_sphere, dist_eq_norm] using hz
  have hn : ‖(r : ℂ) * p‖ = r := by simp [hp', abs_of_nonneg hr.1.le]
  have hp₂ : p.re ^ 2 + p.im ^ 2 = 1 := by
    have h : Complex.normSq p = 1 := by simp [← Complex.sq_norm, hp']
    simpa only [Complex.normSq_apply, pow_two] using h
  have hz₂ : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h : Complex.normSq z = 1 := by simp [← Complex.sq_norm, hz']
    simpa only [Complex.normSq_apply, pow_two] using h
  have hd : ‖z - (r : ℂ) * p‖ ^ 2 = (1 - r) ^ 2 + r * ‖z - p‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination (r ^ 2 - r) * hp₂ + (1 - r) * hz₂
  rw [kernel, radialKernel, poissonKernel_def]
  simp only [dist_eq_norm, sub_zero, hz', hn, one_pow, hd]

private lemma integral_arclength {r : ℝ} (hr : r ∈ Ioo 0 1) {p : ℂ}
    (hp : p ∈ sphere (0 : ℂ) 1) : (∫ z, kernel r p z ∂arclength) = 2 * Real.pi := by
  have hp' : ‖p‖ = 1 := by simpa [mem_sphere, dist_eq_norm] using hp
  have hw : (r : ℂ) * p ∈ ball (0 : ℂ) 1 := by
    simpa [mem_ball, dist_eq_norm, Complex.norm_mul, hp', abs_of_nonneg hr.1.le] using hr.2
  have havg : Real.circleAverage (poissonKernel 0 ((r : ℂ) * p)) 0 1 = 1 := by
    have hf : HarmonicContOnCl (fun _ : ℂ => (1 : ℝ)) (ball (0 : ℂ) 1) := harmonicContOnCl_const
    have heq : poissonKernel 0 ((r : ℂ) * p) • (fun _ : ℂ => (1 : ℝ)) =
        poissonKernel 0 ((r : ℂ) * p) := by
      funext z
      simp [smul_eq_mul]
    simpa only [heq] using hf.circleAverage_poissonKernel_smul hw
  have havg' : Real.circleAverage (kernel r p) 0 1 = 1 := by
    refine (Real.circleAverage_congr_sphere (f₂ := poissonKernel 0 ((r : ℂ) * p)) ?_).trans havg
    intro z hz
    exact kernel_eq_poisson hr hp (by simpa only [abs_one] using hz)
  rw [arclength, integral_map (continuous_circleMap 0 1).aemeasurable
    (kernel_continuous hr p).aestronglyMeasurable]
  rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le, smul_eq_mul] at havg'
  field_simp [Real.two_pi_pos.ne'] at havg'
  linarith

private lemma kernel_cutoff_limit {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun r => radialKernel r δ) (𝓝[<] 1) (𝓝 0) := by
  have hc : ContinuousAt (fun r => radialKernel r δ) 1 := by
    unfold radialKernel
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    simp [hδ.ne']
  simpa [radialKernel] using hc.tendsto.mono_left nhdsWithin_le_nhds

private lemma ratio_toReal {μ dom : Measure ℂ} {p : ℂ}
    (hfin : μ.rnDeriv dom p ≠ ∞)
    (h : Tendsto (fun d : ℝ => μ (closedBall p d) / dom (closedBall p d)) (𝓝[>] 0)
      (𝓝 (μ.rnDeriv dom p))) :
    Tendsto (fun d : ℝ => μ.real (closedBall p d) / dom.real (closedBall p d)) (𝓝[>] 0)
      (𝓝 (μ.rnDeriv dom p).toReal) := by
  simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_div] using
    (ENNReal.continuousAt_toReal hfin).tendsto.comp h

private lemma derivative_le (μ ν dom : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [IsFiniteMeasure dom] (hμ : μ ≤ dom) (hν : ν ≤ dom) (hσ : arclength ≤ dom) {p : ℂ}
    (hp : p ∈ sphere (0 : ℂ) 1)
    (hμlim : Tendsto (fun d : ℝ => μ.real (closedBall p d) / dom.real (closedBall p d))
      (𝓝[>] 0) (𝓝 (μ.rnDeriv dom p).toReal))
    (hνlim : Tendsto (fun d : ℝ => ν.real (closedBall p d) / dom.real (closedBall p d))
      (𝓝[>] 0) (𝓝 (ν.rnDeriv dom p).toReal))
    (hlim : Tendsto (fun r => (∫ z, kernel r p z ∂μ) - ∫ z, kernel r p z ∂ν) (𝓝[<] 1) (𝓝 0)) :
    (μ.rnDeriv dom p).toReal ≤ (ν.rnDeriv dom p).toReal := by
  by_contra! hn
  obtain ⟨a, ha, haμ⟩ := exists_between hn
  obtain ⟨b, hab, hb⟩ := exists_between haμ
  have ha₀ : 0 ≤ a := ENNReal.toReal_nonneg.trans ha.le
  have hb₀ : 0 ≤ b := ha₀.trans hab.le
  have he : ∀ᶠ d in 𝓝[>] (0 : ℝ), ν.real (closedBall p d) / dom.real (closedBall p d) < a ∧
      b < μ.real (closedBall p d) / dom.real (closedBall p d) :=
    ((tendsto_order.mp hνlim).2 _ ha).and ((tendsto_order.mp hμlim).1 _ hb)
  obtain ⟨δ, hδ, hbound⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  have hbnd (d : ℝ) (hd : d ∈ Ioo 0 δ) :
      ν.real (closedBall p d) ≤ a * dom.real (closedBall p d) ∧
      b * dom.real (closedBall p d) ≤ μ.real (closedBall p d) := by
    by_cases hz : dom (closedBall p d) = 0
    · have hμz : μ (closedBall p d) = 0 := le_antisymm ((hμ _).trans_eq hz) bot_le
      have hνz : ν (closedBall p d) = 0 := le_antisymm ((hν _).trans_eq hz) bot_le
      simp [measureReal_def, hz, hμz, hνz]
    · have hz' : 0 < dom.real (closedBall p d) := ENNReal.toReal_pos hz (measure_ne_top _ _)
      obtain ⟨h₁, h₂⟩ := hbound hd
      exact ⟨(div_lt_iff₀ hz').mp h₁ |>.le, (lt_div_iff₀ hz').mp h₂ |>.le⟩
  have hr : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Ioo 0 1 :=
    mem_nhdsLT_iff_exists_Ioo_subset.mpr ⟨0, mem_Iio.mpr zero_lt_one, subset_rfl⟩
  have hlarge : ∀ᶠ r in 𝓝[<] (1 : ℝ),
      (b - a) * (2 * Real.pi - radialKernel r δ * arclength.real univ) -
        radialKernel r δ * ν.real univ ≤
      (∫ z, kernel r p z ∂μ) - ∫ z, kernel r p z ∂ν := by
    filter_upwards [hr] with r hr'
    have hν' := truncated_compare ν dom hr' hδ ha₀ p (fun d hd => (hbnd d hd).1)
    have hμ' := truncated_compare dom μ hr' hδ (inv_nonneg.mpr hb₀) p (fun d hd => by
      have h := (hbnd d hd).2
      have hp : 0 < b := ha₀.trans_lt hab
      rw [← div_eq_inv_mul, le_div_iff₀ hp]
      nlinarith)
    have hμ'' : b * (∫ z, truncated r p δ z ∂dom) ≤ ∫ z, truncated r p δ z ∂μ := by
      have hp : 0 < b := ha₀.trans_lt hab
      rwa [← div_eq_inv_mul, le_div_iff₀ hp, mul_comm] at hμ'
    have hσ₁ := truncated_error arclength hr' p δ
    have hσ₂ := integral_mono_measure hσ
      (Eventually.of_forall (truncated_nonneg r p δ)) (truncated_integrable dom hr' p δ)
    rw [integral_arclength hr' hp] at hσ₁
    have hdom' : 2 * Real.pi - radialKernel r δ * arclength.real univ ≤
        ∫ z, truncated r p δ z ∂dom := by linarith
    have hm := integral_mono (truncated_integrable μ hr' p δ) (kernel_integrable μ hr' p)
      (truncated_le_kernel hr' p δ)
    have hn := truncated_error ν hr' p δ
    linarith [mul_le_mul_of_nonneg_left hdom' (sub_nonneg.mpr hab.le)]
  have hconst : Tendsto (fun r : ℝ =>
      (b - a) * (2 * Real.pi - radialKernel r δ * arclength.real univ) -
        radialKernel r δ * ν.real univ) (𝓝[<] 1) (𝓝 ((b - a) * (2 * Real.pi))) := by
    have h₁ := kernel_cutoff_limit hδ
    simpa using (tendsto_const_nhds.mul (tendsto_const_nhds.sub (h₁.mul_const (arclength.real univ)))).sub
      (h₁.mul_const (ν.real univ))
  exact (not_le_of_gt (mul_pos (sub_pos.mpr hab) Real.two_pi_pos))
    (le_of_tendsto_of_tendsto hconst hlim hlarge)

private lemma measure_eq_of_radial_zero (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ (sphere (0 : ℂ) 1)ᶜ = 0) (hν : ν (sphere (0 : ℂ) 1)ᶜ = 0)
    (h : ∀ p ∈ sphere (0 : ℂ) 1, Tendsto (fun r =>
      (∫ z, kernel r p z ∂μ) - ∫ z, kernel r p z ∂ν) (𝓝[<] 1) (𝓝 0)) : μ = ν := by
  let dom := μ + ν + arclength
  haveI : IsFiniteMeasure dom := by dsimp [dom]; infer_instance
  have hμdom : μ ≤ dom := le_trans (Measure.le_add_right le_rfl) (Measure.le_add_right le_rfl)
  have hνdom : ν ≤ dom := le_trans (Measure.le_add_left le_rfl) (Measure.le_add_right le_rfl)
  have hσdom : arclength ≤ dom := Measure.le_add_left le_rfl
  have hdom : dom (sphere (0 : ℂ) 1)ᶜ = 0 := by simp [dom, Measure.add_apply, hμ, hν, arclength_supported]
  have hp : ∀ᵐ p ∂dom, p ∈ sphere (0 : ℂ) 1 := by exact ae_iff.mpr hdom
  have hRN : μ.rnDeriv dom =ᵐ[dom] ν.rnDeriv dom := by
    filter_upwards [hp, Besicovitch.ae_tendsto_rnDeriv μ dom, Besicovitch.ae_tendsto_rnDeriv ν dom,
      μ.rnDeriv_lt_top dom, ν.rnDeriv_lt_top dom] with p hp h₁ h₂ h₃ h₄
    have hm := ratio_toReal h₃.ne h₁
    have hn := ratio_toReal h₄.ne h₂
    have hle := derivative_le μ ν dom hμdom hνdom hσdom hp hm hn (h p hp)
    have hge := derivative_le ν μ dom hνdom hμdom hσdom hp hn hm (by
      simpa only [neg_sub, neg_zero] using (h p hp).neg)
    exact (ENNReal.toReal_eq_toReal_iff' h₃.ne h₄.ne).mp (le_antisymm hle hge)
  calc
    μ = dom.withDensity (μ.rnDeriv dom) := (μ.withDensity_rnDeriv_eq dom (Measure.absolutelyContinuous_of_le hμdom)).symm
    _ = dom.withDensity (ν.rnDeriv dom) := withDensity_congr_ae hRN
    _ = ν := ν.withDensity_rnDeriv_eq dom (Measure.absolutelyContinuous_of_le hνdom)

private lemma circle_map_supported (μ : Measure Circle) :
    μ.map Subtype.val (sphere (0 : ℂ) 1)ᶜ = 0 := by
  rw [Measure.map_apply measurable_subtype_coe isClosed_sphere.measurableSet.compl]
  have h : Subtype.val ⁻¹' (sphere (0 : ℂ) 1)ᶜ = (∅ : Set Circle) := by
    exact Set.eq_empty_iff_forall_notMem.mpr (fun x hx => hx x.property)
  rw [h, measure_empty]

private lemma signed_poisson_zero (μ : SignedMeasure Circle)
    (h : ∀ p : Circle, Tendsto (fun r => signedPoisson μ r p) (𝓝[<] 1) (𝓝 0)) : μ = 0 := by
  let p := μ.toJordanDecomposition.posPart
  let n := μ.toJordanDecomposition.negPart
  have hp : p.map Subtype.val = n.map Subtype.val := by
    apply measure_eq_of_radial_zero _ _ (circle_map_supported _) (circle_map_supported _)
    intro z hz
    exact h ⟨z, hz⟩
  have he := (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).map_injective hp
  rw [← μ.toSignedMeasure_toJordanDecomposition]
  change p.toSignedMeasure - n.toSignedMeasure = 0
  rw [Measure.toSignedMeasure_congr he, sub_self]

end OMA.S_mo_407189

open OMA.S_mo_407189 MeasureTheory Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_407189.main := by
  intro μ h
  have hr : μ.re = 0 := signed_poisson_zero _ (fun p => by
    simpa [poisson, Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp (h p))
  have hi : μ.im = 0 := signed_poisson_zero _ (fun p => by
    simpa [poisson, Function.comp_def] using Complex.continuous_im.continuousAt.tendsto.comp (h p))
  rw [← μ.toComplexMeasure_to_signedMeasure, hr, hi]
  apply VectorMeasure.ext
  intro s hs
  rfl
