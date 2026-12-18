import OMAStatements.S_mo_311106

/-
Rellich compactness for the Riemannian energy used by the weak graph.
The required statement, for every universe u, is

∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [IsManifold 𝓘(ℝ, Model n) ∞ M] [MeasurableSpace M] [BorelSpace M]
  (g : Metric n M) (μ : Measure M) [IsFiniteMeasure μ],
  IsRiemannianVolume g μ →
  ∀ B : ℝ, TotallyBounded (smoothToL2 μ '' {f : SmoothFun n M |
    ‖smoothToL2 μ f‖ ≤ B ∧ (∫ x, (differentialPairing g f f x).re ∂μ) ≤ B})
-/

open Module InnerProductSpace Module.End OMA.S_mo_311106 Bundle Filter Manifold MeasureTheory Set UniformSpace
open scoped NNReal Matrix BigOperators ContDiff ENNReal Manifold Topology InnerProductSpace

noncomputable section
namespace OMA.MO311106


private theorem norm_integral_sq_le {A F : Type*} [MeasurableSpace A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {μ : Measure A}
    [IsProbabilityMeasure μ] {g : A → F} (hg : Integrable g μ)
    (hg₂ : Integrable (fun t ↦ ‖g t‖ ^ 2) μ) :
    ‖∫ t, g t ∂μ‖ ^ 2 ≤ ∫ t, ‖g t‖ ^ 2 ∂μ := by
  have h := norm_integral_le_integral_norm (μ := μ) g
  have hn : 0 ≤ ∫ t, ‖g t‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
  refine ((sq_le_sq₀ (norm_nonneg _) hn).mpr h).trans ?_
  exact (convexOn_pow (𝕜 := ℝ) 2).map_integral_le ((continuous_pow 2).continuousOn)
    isClosed_Ici (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hg.norm hg₂

private theorem translation_line_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℂ) (hf : ContDiff ℝ 1 f) (x a : E) :
    ‖f (x+a) - f x‖ ^ 2 ≤ ∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (x+t • a)‖ ^ 2 * ‖a‖ ^ 2 := by
  let g : ℝ → ℂ := fun t ↦ fderiv ℝ f (x+t • a) a
  have hcont : Continuous g := (hf.continuous_fderiv (by norm_num) |>.comp
    (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ ↦ f (x+t • a)) (g t) t := by
    exact ((hf.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const a)) |>.congr_deriv (by simp [g])
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hd t) (hcont.intervalIntegrable (μ := volume) 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one, one_smul, zero_smul, add_zero] at hftc
  letI : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ⟨by simp [Measure.restrict_apply, Real.volume_Ioc]⟩
  rw [← hftc]
  refine (norm_integral_sq_le (hcont.integrableOn_Ioc) (hcont.norm.pow 2).integrableOn_Ioc).trans ?_
  refine integral_mono (hcont.norm.pow 2).integrableOn_Ioc ?_ (fun t ↦ ?_)
  · exact (((hf.continuous_fderiv (by norm_num)).comp
      (continuous_const.add (continuous_id.smul continuous_const))).norm.pow 2 |>.mul
      (continuous_const : Continuous fun _ : ℝ ↦ ‖a‖^2)).integrableOn_Ioc
  · rw [← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
      ((fderiv ℝ f (x+t • a)).le_opNorm a)

private theorem translation_energy_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (f : E → ℂ) (hf : ContDiff ℝ 1 f) (a : E) :
    (∫⁻ x, ENNReal.ofReal (‖f (x + a) - f x‖^2) ∂μ) ≤
      ENNReal.ofReal (‖a‖^2) * ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ f x‖^2) ∂μ := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  letI : IsProbabilityMeasure ν := ⟨by simp [ν, Measure.restrict_apply, Real.volume_Ioc]⟩
  let G : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (‖fderiv ℝ f x‖^2)
  have hc : Continuous (fun x ↦ ‖fderiv ℝ f x‖^2) := (hf.continuous_fderiv (by norm_num)).norm.pow 2
  have hG : Measurable G := hc.measurable.ennreal_ofReal
  calc
    _ ≤ ∫⁻ x, ∫⁻ t, ENNReal.ofReal (‖a‖^2) * G (x + t • a) ∂ν ∂μ := by
      refine lintegral_mono fun x ↦ (ENNReal.ofReal_le_ofReal (translation_line_bound f hf x a)).trans_eq ?_
      have h : Integrable (fun t : ℝ ↦ ‖fderiv ℝ f (x+t • a)‖ ^ 2 * ‖a‖ ^ 2) ν :=
        ((hc.comp (continuous_const.add (continuous_id.smul continuous_const))).mul
          continuous_const).integrableOn_Ioc
      rw [ofReal_integral_eq_lintegral_ofReal h (Filter.Eventually.of_forall fun _ ↦ by positivity)]
      congr 1
      funext t
      simp [G, ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
    _ = ∫⁻ t, ∫⁻ x, ENNReal.ofReal (‖a‖^2) * G (x + t • a) ∂μ ∂ν := by
      apply lintegral_lintegral_swap
      exact ((measurable_const (a := ENNReal.ofReal (‖a‖^2))).mul
        (hG.comp (by fun_prop : Measurable fun p : E × ℝ ↦ p.1 + p.2 • a))).aemeasurable
    _ = _ := by
      have htrans (t : ℝ) :
          (∫⁻ x, ENNReal.ofReal (‖a‖^2) * G (x + t • a) ∂μ) =
          ENNReal.ofReal (‖a‖^2) * ∫⁻ x, G x ∂μ := by
        calc
          _ = ENNReal.ofReal (‖a‖^2) * ∫⁻ x, G (x + t • a) ∂μ :=
            lintegral_const_mul _ (hG.comp (measurable_id.add measurable_const))
          _ = _ := congrArg (_ * ·) (lintegral_add_right_eq_self (μ := μ) G (t • a))
      rw [lintegral_congr htrans, lintegral_const]
      have hνone : ν Set.univ = 1 := measure_univ
      rw [hνone, mul_one]

private theorem averaging_energy_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ ν : Measure E) [Measure.IsAddHaarMeasure μ] [IsProbabilityMeasure ν]
    (f : E → ℂ) (hf : ContDiff ℝ 1 f) {ε : ℝ} (hε : 0 ≤ ε)
    (hν : ∀ᵐ a ∂ν, ‖a‖ ≤ ε)
    (hi : ∀ x, Integrable (fun a ↦ f (x + a) - f x) ν)
    (hi₂ : ∀ x, Integrable (fun a ↦ ‖f (x + a) - f x‖^2) ν) :
    (∫⁻ x, ENNReal.ofReal (‖(∫ a, f (x+a) ∂ν) - f x‖^2) ∂μ) ≤
      ENNReal.ofReal (ε^2) * ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ f x‖^2) ∂μ := by
  calc
    _ ≤ ∫⁻ x, ∫⁻ a, ENNReal.ofReal (‖f (x+a) - f x‖^2) ∂ν ∂μ := by
      refine lintegral_mono fun x ↦ ?_
      have hn := norm_integral_sq_le (hi x) (hi₂ x)
      have hfi : Integrable (fun a ↦ f (x+a)) ν := by
        have he : (fun a ↦ f (x+a)) = (fun a ↦ f (x+a) - f x) + (fun _ ↦ f x) := by
          funext a
          exact (sub_add_cancel _ _).symm
        rw [he]
        exact (hi x).add (integrable_const (f x))
      have hνone : ν.real Set.univ = 1 := by simp [Measure.real]
      rw [integral_sub hfi (integrable_const _), integral_const, hνone, one_smul] at hn
      rw [← ofReal_integral_eq_lintegral_ofReal (hi₂ x)
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hn
    _ = ∫⁻ a, ∫⁻ x, ENNReal.ofReal (‖f (x+a) - f x‖^2) ∂μ ∂ν := by
      apply lintegral_lintegral_swap
      exact ((hf.continuous.measurable.comp (measurable_fst.add measurable_snd)).sub
        (hf.continuous.measurable.comp measurable_fst)).norm.pow_const 2
          |>.ennreal_ofReal |>.aemeasurable
    _ ≤ ∫⁻ _a, ENNReal.ofReal (ε^2) * ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ f x‖^2) ∂μ ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hν] with a ha
      refine (translation_energy_bound μ f hf a).trans ?_
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
        ((sq_le_sq₀ (norm_nonneg _) hε).mpr ha)) zero_le
    _ = _ := by simp

private theorem bump_smoothing_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] {ε : ℝ} (hε : 0 < ε) :
    ∃ k : E → ℝ, HasCompactSupport k ∧
      (∀ a, a ∉ Metric.ball 0 ε → k a = 0) ∧
      (∃ A : ℝ≥0, LipschitzWith A k) ∧
      ∀ f : E → ℂ, ContDiff ℝ 1 f → HasCompactSupport f →
        (∫⁻ x, ENNReal.ofReal (‖(∫ y, k (y-x) • f y ∂μ) - f x‖^2) ∂μ) ≤
          ENNReal.ofReal (ε^2) * ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ f x‖^2) ∂μ := by
  let b : ContDiffBump (0 : E) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  let k := b.normed μ
  have hk : HasCompactSupport k := b.hasCompactSupport_normed
  have hkd : ContDiff ℝ 1 k := b.contDiff_normed
  have hk0 (a : E) (ha : a ∉ Metric.ball 0 ε) : k a = 0 := by
    apply Function.notMem_support.mp
    change a ∉ Function.support (b.normed μ)
    rw [b.support_normed_eq]
    exact ha
  refine ⟨k, hk, hk0, hkd.lipschitzWith_of_hasCompactSupport hk (by simp), fun f hf hfC ↦ ?_⟩
  let q : E → ℝ≥0 := fun a ↦ ⟨k a, b.nonneg_normed (μ := μ) a⟩
  have hq : Measurable q := hkd.continuous.subtype_mk _ |>.measurable
  have hq' : (fun a ↦ (↑(q a) : ℝ≥0∞)) = fun a ↦ ENNReal.ofReal (k a) := by
    ext a
    rw [ENNReal.ofReal_eq_coe_nnreal (b.nonneg_normed (μ := μ) a)]
    rfl
  let ν := μ.withDensity (fun a ↦ (q a : ℝ≥0∞))
  haveI : IsProbabilityMeasure ν := ⟨by
    dsimp only [ν]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hq',
      ← ofReal_integral_eq_lintegral_ofReal
        (hkd.continuous.integrable_of_hasCompactSupport hk) (Filter.Eventually.of_forall fun a ↦ b.nonneg_normed (μ := μ) a),
      b.integral_normed, ENNReal.ofReal_one]⟩
  have hv : ∀ᵐ a ∂ν, ‖a‖ ≤ ε := by
    rw [show ν = μ.withDensity (fun a ↦ ENNReal.ofReal (k a)) from congrArg μ.withDensity hq',
      ae_withDensity_iff hkd.continuous.measurable.ennreal_ofReal]
    filter_upwards with a ha
    by_contra! h
    have hka := hk0 a (by simpa only [Metric.mem_ball, dist_zero_right] using not_lt.mpr h.le)
    simp [hka] at ha
  obtain ⟨B, hB⟩ := hfC.exists_bound_of_continuous hf.continuous
  have hfi (x : E) : Integrable (fun a ↦ f (x+a) - f x) ν :=
    (integrable_const (2 * B)).mono'
      ((hf.continuous.comp (continuous_const.add continuous_id)).sub continuous_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun a ↦ (norm_sub_le _ _).trans (by linarith [hB (x+a), hB x]))
  have hfi₂ (x : E) : Integrable (fun a ↦ ‖f (x+a) - f x‖^2) ν :=
    (integrable_const ((2 * B)^2)).mono'
      (((hf.continuous.comp (continuous_const.add continuous_id)).sub continuous_const).norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun a ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (sq_le_sq₀ (norm_nonneg _) (by linarith [hB x, norm_nonneg (f x)])).mpr
          ((norm_sub_le _ _).trans (by linarith [hB (x+a), hB x])))
  have htranslate (x : E) : (∫ a, f (x+a) ∂ν) = ∫ y, k (y-x) • f y ∂μ := by
    rw [integral_withDensity_eq_integral_smul hq]
    let G := fun y ↦ k (y-x) • f y
    rw [← integral_add_left_eq_self (μ := μ) G x]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro a
    change k a • f (x+a) = k (x+a-x) • f (x+a)
    rw [add_comm x a, add_sub_cancel_right]
  simpa only [htranslate] using averaging_energy_bound μ ν f hf hε.le hv hfi hfi₂



private theorem kernel_integral_bounds {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    (k : E → ℝ) {A : ℝ≥0} (hkl : LipschitzWith A k)
    {B C : ℝ} (hB : 0 ≤ B) (hkB : ∀ x, ‖k x‖ ≤ B)
    (f : E → ℂ) (hf : Integrable f μ) (hC : ∫ t, ‖f t‖ ∂μ ≤ C) :
    let F := fun x ↦ ∫ y, k (y-x) • f y ∂μ
    (∀ x, ‖F x‖ ≤ B * C) ∧
    ∀ x z, dist (F x) (F z) ≤ (A : ℝ) * C * dist x z := by
  let F := fun x ↦ ∫ y, k (y-x) • f y ∂μ
  have hi (x : E) : Integrable (fun y ↦ k (y-x) • f y) μ := by
    refine (hf.norm.const_mul B).mono' ?_ ?_
    · exact (hkl.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable.smul
        hf.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun y ↦ by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hkB _) (norm_nonneg _)
  constructor
  · intro x
    change ‖F x‖ ≤ B * C
    calc
      _ ≤ ∫ y, B * ‖f y‖ ∂μ := norm_integral_le_of_norm_le
        (hf.norm.const_mul B) (Filter.Eventually.of_forall fun y ↦ by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (hkB _) (norm_nonneg _))
      _ = B * ∫ y, ‖f y‖ ∂μ := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hC hB
  · intro x z
    change dist (F x) (F z) ≤ (A : ℝ) * C * dist x z
    rw [dist_eq_norm_sub, show F x - F z = ∫ y, (k (y-x) - k (y-z)) • f y ∂μ from by
      simp_rw [sub_smul]
      exact (integral_sub (hi x) (hi z)).symm]
    calc
      _ ≤ ∫ y, ((A : ℝ) * dist x z) * ‖f y‖ ∂μ :=
        norm_integral_le_of_norm_le (hf.norm.const_mul _)
          (Filter.Eventually.of_forall fun y ↦ by
            rw [norm_smul]
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            have h := hkl.dist_le_mul (y-x) (y-z)
            rwa [Real.dist_eq, ← Real.norm_eq_abs, dist_sub_left] at h)
      _ = ((A : ℝ) * dist x z) * ∫ y, ‖f y‖ ∂μ := integral_const_mul _ _
      _ ≤ _ := by
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC A.coe_nonneg) dist_nonneg

private theorem totallyBounded_kernel_family {ι E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    {T : Set E} (hT : IsCompact T)
    (k : E → ℝ) {A : ℝ≥0} (hkl : LipschitzWith A k)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hkB : ∀ x, ‖k x‖ ≤ B)
    (f : ι → E → ℂ) (hf : ∀ i, Integrable (f i) μ)
    (hC' : ∀ i, ∫ t, ‖f i t‖ ∂μ ≤ C) :
    letI : CompactSpace T := isCompact_iff_compactSpace.mp hT
    ∃ F : ι → C(T, ℂ),
      (∀ i x, F i x = ∫ y, k (y - (x : E)) • f i y ∂μ) ∧
      TotallyBounded (Set.range F) := by
  letI : CompactSpace T := isCompact_iff_compactSpace.mp hT
  let G : ι → T → ℂ := fun i x ↦ ∫ y, k (y - (x : E)) • f i y ∂μ
  have hb (i : ι) := kernel_integral_bounds μ k hkl hB hkB (f i) (hf i) (hC' i)
  let L : ℝ≥0 := ⟨(A : ℝ) * C, mul_nonneg A.coe_nonneg hC⟩
  have hLip (i : ι) : LipschitzWith L (G i) :=
    LipschitzWith.of_dist_le_mul fun x z ↦ (hb i).2 x z
  let F : ι → C(T, ℂ) := fun i ↦ ⟨G i, (hLip i).continuous⟩
  let S : Set (BoundedContinuousFunction T ℂ) := Set.range (fun i ↦ ContinuousMap.equivBoundedOfCompact T ℂ (F i))
  have hc : IsCompact (closure S) := by
    apply BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 (B*C))
      (isCompact_closedBall _ _)
    · rintro _ x ⟨i, rfl⟩
      change dist (G i x) 0 ≤ B * C
      rw [dist_zero_right]
      exact (hb i).1 x
    · apply UniformEquicontinuous.equicontinuous
      rw [Metric.uniformEquicontinuous_iff]
      intro ε hε
      refine ⟨ε / (↑L + 1), by positivity, ?_⟩
      intro x z hx u
      obtain ⟨i, hi⟩ := u.property
      have hd := (hLip i).dist_le_mul x z
      have hden : (0 : ℝ) < ↑L + 1 := by positivity
      have h₁ := (lt_div_iff₀ hden).mp hx
      have h₂ : (↑L : ℝ) * dist x z ≤ dist x z * (↑L + 1) := by
        rw [mul_comm (↑L : ℝ)]
        exact mul_le_mul_of_nonneg_left (by linarith) dist_nonneg
      exact hi ▸ hd.trans_lt (h₂.trans_lt h₁)
  refine ⟨F, fun _ _ ↦ rfl, ?_⟩
  have hs : TotallyBounded S := hc.totallyBounded.subset subset_closure
  have huc : UniformContinuous (BoundedContinuousFunction.toContinuousMap : BoundedContinuousFunction T ℂ → C(T, ℂ)) :=
    (show Isometry (BoundedContinuousFunction.toContinuousMap : BoundedContinuousFunction T ℂ → C(T, ℂ)) from
      Isometry.of_dist_eq BoundedContinuousFunction.dist_toContinuousMap).uniformContinuous
  have hsu := hs.image huc
  apply hsu.subset
  rintro _ ⟨i, rfl⟩
  exact Set.mem_image_of_mem _ (Set.mem_range_self i)



private theorem totallyBounded_of_uniform_approx {ι E : Type*} [PseudoMetricSpace E]
    (f : ι → E) (h : ∀ ε > (0 : ℝ), ∃ g : ι → E, TotallyBounded (Set.range g) ∧
      ∀ i, dist (f i) (g i) < ε) :
    TotallyBounded (Set.range f) := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨t, htf, ht⟩ := Metric.totallyBounded_iff.mp hg (ε / 2) (half_pos hε)
  refine ⟨t, htf, ?_⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨y, hy, hyi⟩ := mem_iUnion₂.mp (ht (mem_range_self i))
  refine mem_iUnion₂.mpr ⟨y, hy, ?_⟩
  have hgiy := Metric.mem_ball.mp hyi
  exact Metric.mem_ball.mpr ((dist_triangle (f i) (g i) y).trans_lt
    (by linarith [add_lt_add (hfg i) hgiy]))

private theorem continuousMap_dist_lintegral {E : Type*} [TopologicalSpace E]
    [CompactSpace E] [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [IsFiniteMeasure ν]
    (f h : C(E, ℂ)) :
    ENNReal.ofReal (dist (ContinuousMap.toLp 2 ν ℂ f) (ContinuousMap.toLp 2 ν ℂ h) ^ 2) =
      ∫⁻ x, ENNReal.ofReal (‖f x - h x‖ ^ 2) ∂ν := by
  rw [dist_eq_norm_sub, ← map_sub, norm_sq_eq_re_inner (𝕜 := ℂ), ContinuousMap.inner_toLp]
  let F : C(E, ℂ) := f - h
  change ENNReal.ofReal (RCLike.re (∫ x, F x * star (F x) ∂ν)) = _
  have hi : Integrable (fun x ↦ F x * star (F x)) ν :=
    (F.continuous.mul F.continuous.star).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (x : E) : (F x * star (F x)).re = ‖f x - h x‖ ^ 2 := by
    change (F x * star (F x)).re = ‖F x‖ ^ 2
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [← integral_re hi]
  change ENNReal.ofReal (∫ x, (F x * star (F x)).re ∂ν) = _
  simp_rw [he]
  apply ofReal_integral_eq_lintegral_ofReal
  · exact ((f.continuous.sub h.continuous).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact Filter.Eventually.of_forall fun _ ↦ sq_nonneg _

private theorem isFiniteMeasure_comap_compact {E : Type*} [TopologicalSpace E]
    [T2Space E] [MeasurableSpace E] [BorelSpace E] (ν : Measure E)
    [IsFiniteMeasureOnCompacts ν] {T : Set E} (hT : IsCompact T) :
    IsFiniteMeasure (Measure.comap (Subtype.val : T → E) ν) := by
  refine ⟨?_⟩
  rw [Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ ↦ hT.isClosed.measurableSet.subtype_image) ν MeasurableSet.univ, Set.image_univ, Subtype.range_coe]
  exact hT.measure_lt_top

private theorem euclidean_local_compactness {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [Measure.IsAddHaarMeasure ν] {T : Set E} (hT : IsCompact T)
    (f : ι → E → ℂ) (hf : ∀ i, ContDiff ℝ 1 (f i)) (hfC : ∀ i, HasCompactSupport (f i))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hL : ∀ i, ∫ x, ‖f i x‖ ∂ν ≤ B)
    (hD : ∀ i, (∫⁻ x, ENNReal.ofReal (‖fderiv ℝ (f i) x‖ ^ 2) ∂ν) ≤ ENNReal.ofReal A) :
    letI : CompactSpace T := isCompact_iff_compactSpace.mp hT
    let νT := Measure.comap (Subtype.val : T → E) ν
    letI : IsFiniteMeasure νT := isFiniteMeasure_comap_compact ν hT
    TotallyBounded (range (fun i ↦ ContinuousMap.toLp 2 νT ℂ
      (⟨fun x : T ↦ f i x, (hf i).continuous.comp continuous_subtype_val⟩ : C(T, ℂ)))) := by
  dsimp only
  letI : CompactSpace T := isCompact_iff_compactSpace.mp hT
  let νT := Measure.comap (Subtype.val : T → E) ν
  letI : IsFiniteMeasure νT := isFiniteMeasure_comap_compact ν hT
  let F : ι → C(T, ℂ) := fun i ↦ ⟨fun x ↦ f i x,
    (hf i).continuous.comp continuous_subtype_val⟩
  let L : C(T, ℂ) →L[ℂ] Lp ℂ 2 νT := ContinuousMap.toLp 2 νT ℂ
  change TotallyBounded (range (L ∘ F))
  apply totallyBounded_of_uniform_approx
  intro δ hδ
  let ε := δ / (2 * (Real.sqrt A + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨k, hk, _, ⟨K, hkL⟩, herror⟩ := bump_smoothing_bound ν hε
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuous hkL.continuous
  obtain ⟨G, hG, hGT⟩ := totallyBounded_kernel_family ν hT k hkL
    (le_max_right C 0) hB (fun x ↦ (hC x).trans (le_max_left _ _)) f
    (fun i ↦ (hf i).continuous.integrable_of_hasCompactSupport (hfC i)) hL
  have hLG : TotallyBounded (range (L ∘ G)) := by
    rw [range_comp]
    exact hGT.image L.uniformContinuous
  refine ⟨L ∘ G, hLG, fun i ↦ ?_⟩
  have herr := herror (f i) (hf i) (hfC i)
  have hE : (∫⁻ x, ENNReal.ofReal (‖(∫ y, k (y - x) • f i y ∂ν) - f i x‖ ^ 2)
      ∂ν.restrict T) ≤ ENNReal.ofReal (ε ^ 2 * A) := by
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (‖(∫ y, k (y - x) • f i y ∂ν) - f i x‖ ^ 2) ∂ν :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _ ≤ ENNReal.ofReal (ε ^ 2) * ENNReal.ofReal A :=
        herr.trans (mul_le_mul' le_rfl (hD i))
      _ = _ := (ENNReal.ofReal_mul (sq_nonneg _)).symm
  have hle : ENNReal.ofReal (dist (L (G i)) (L (F i)) ^ 2) ≤ ENNReal.ofReal (ε ^ 2 * A) := by
    rw [continuousMap_dist_lintegral]
    simp only [hG, F, ContinuousMap.coe_mk]
    exact (lintegral_subtype_comap (μ := ν) hT.isClosed.measurableSet
      (fun x : E ↦ ENNReal.ofReal (‖(∫ y, k (y - x) • f i y ∂ν) - f i x‖ ^ 2))).le.trans hE
  have hsq := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg ε) hA)).mp hle
  have hsmall : ε * Real.sqrt A < δ := by
    dsimp [ε]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg A, mul_pos hδ (show 0 < Real.sqrt A + 1 by positivity)]
  rw [Function.comp_apply, Function.comp_apply, dist_comm]
  apply (sq_lt_sq₀ dist_nonneg hδ.le).mp
  calc
    _ ≤ ε ^ 2 * A := hsq
    _ = (ε * Real.sqrt A) ^ 2 := by rw [mul_pow, Real.sq_sqrt hA]
    _ < δ ^ 2 := (sq_lt_sq₀ (by positivity) hδ.le).mpr hsmall


private theorem totallyBounded_of_finite_distance_control {J ι E : Type*} [Fintype J]
    [MetricSpace E] {F : J → Type*} [∀ j, MetricSpace (F j)] [∀ j, CompleteSpace (F j)]
    (p : ι → E) (q : ι → ∀ j, F j) (C : J → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hq : ∀ j, TotallyBounded (range (fun i ↦ q i j)))
    (hd : ∀ i k, dist (p i) (p k) ^ 2 ≤ ∑ j, C j * dist (q i j) (q k j) ^ 2) :
    TotallyBounded (range p) := by
  classical
  let S := ∑ j, C j
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ hC j
  let K : ℝ≥0 := ⟨Real.sqrt S, Real.sqrt_nonneg S⟩
  have hle (i k : ι) : dist (p i) (p k) ≤ K * dist (q i) (q k) := by
    apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
    change dist (p i) (p k) ^ 2 ≤ (Real.sqrt S * dist (q i) (q k)) ^ 2
    rw [mul_pow, Real.sq_sqrt hS]
    refine (hd i k).trans ?_
    rw [show S = ∑ j, C j from rfl, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ dist_nonneg dist_nonneg).mpr (dist_le_pi_dist (q i) (q k) j)) (hC j)
  let r : range q → ι := fun x ↦ Classical.choose x.property
  have hr (x : range q) : q (r x) = x.val := Classical.choose_spec x.property
  have hLip : LipschitzWith K (p ∘ r) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (p (r x)) (p (r y)) ≤ (K : ℝ) * dist x.val y.val
    simpa only [hr] using hle (r x) (r y)
  have hK : IsCompact {x : ∀ j, F j | ∀ j, x j ∈ closure (range (fun i ↦ q i j))} :=
    isCompact_pi_infinite fun j ↦
      isCompact_iff_totallyBounded_isComplete.mpr ⟨(hq j).closure, isClosed_closure.isComplete⟩
  have ht : TotallyBounded (range q) := hK.totallyBounded.subset (by
    rintro _ ⟨i, rfl⟩ j
    exact subset_closure (mem_range_self i))
  have hU : TotallyBounded (univ : Set (range q)) := by
    apply (totallyBounded_image_iff isUniformEmbedding_subtype_val.isUniformInducing).mp
    simpa only [image_univ, Subtype.range_coe] using ht
  refine (hU.image hLip.uniformContinuous).subset ?_
  rintro _ ⟨i, rfl⟩
  let x : range q := ⟨q i, mem_range_self i⟩
  refine ⟨x, mem_univ _, ?_⟩
  apply dist_eq_zero.mp
  have h := hle (r x) i
  rw [hr x, show x.val = q i from rfl, dist_self, mul_zero] at h
  exact le_antisymm h dist_nonneg

private theorem squared_distance_of_finite_cover {J A : Type*} [Fintype J]
    [MeasurableSpace A] (μ : Measure A) (U : J → Set A) (hU : (⋃ j, U j) = univ)
    (H : A → ℝ≥0∞) (d : ℝ) (D : J → ℝ) (hD : ∀ j, 0 ≤ D j)
    (hd : ENNReal.ofReal (d ^ 2) = ∫⁻ x, H x ∂μ)
    (hb : ∀ j, (∫⁻ x in U j, H x ∂μ) ≤ ENNReal.ofReal (D j)) :
    d ^ 2 ≤ ∑ j, D j := by
  apply (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun j _ ↦ hD j)).mp
  rw [hd, ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hD j)]
  calc
    _ ≤ ∑ j : J, ∫⁻ x in U j, H x ∂μ := by
      simpa only [hU, Measure.restrict_univ, tsum_fintype] using (lintegral_iUnion_le (μ := μ) U H)
    _ ≤ _ := Finset.sum_le_sum fun j _ ↦ hb j

private theorem hilbert_weak_inverse
    {S H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (ι : S → H) (hι : DenseRange ι) (J D : H →L[ℂ] E)
    (hJ : IsCompactOperator J) (hDJ : ‖J‖ * ‖D‖ < 1) :
    ∃ R : E →L[ℂ] E, IsCompactOperator R ∧ ∀ u w : E,
      (∃ f : ℕ → S,
        Tendsto (fun k ↦ J (ι (f k))) atTop (𝓝 u) ∧
        CauchySeq (ι ∘ f) ∧
        ∀ h : S, Tendsto (fun k ↦ ⟪ι h, ι (f k)⟫_ℂ - ⟪J (ι h), D (ι (f k))⟫_ℂ)
          atTop (𝓝 ⟪J (ι h), w⟫_ℂ)) ↔ R w = u := by
  let A : H →L[ℂ] H := 1 - J.adjoint.comp D
  have hnorm : ‖J.adjoint.comp D‖ < 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt (by simpa using hDJ)
  obtain ⟨U, hU⟩ : IsUnit A := isUnit_one_sub_of_norm_lt_one hnorm
  let I : H →L[ℂ] H := ↑U⁻¹
  have hAI (v : H) : A (I v) = v := by
    rw [← hU]
    change ((↑U : H →L[ℂ] H) * (↑U⁻¹ : H →L[ℂ] H)) v = v
    simp
  have hIA (v : H) : I (A v) = v := by
    rw [← hU]
    change ((↑U⁻¹ : H →L[ℂ] H) * (↑U : H →L[ℂ] H)) v = v
    simp
  have hweak (v t : H) : ⟪t, A v⟫_ℂ = ⟪t, v⟫_ℂ - ⟪J t, D v⟫_ℂ := by
    change ⟪t, v - J.adjoint (D v)⟫_ℂ = _
    rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right]
  let R := J.comp (I.comp J.adjoint)
  refine ⟨R, hJ.comp_clm _, fun u w ↦ ?_⟩
  constructor
  · rintro ⟨f, hu, hc, hw⟩
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
    have hu' : J v = u := tendsto_nhds_unique (J.continuous.continuousAt.tendsto.comp hv) hu
    have hev (h : S) : ⟪ι h, A v⟫_ℂ = ⟪ι h, J.adjoint w⟫_ℂ := by
      rw [ContinuousLinearMap.adjoint_inner_right]
      refine tendsto_nhds_unique ?_ (hw h)
      simpa only [Function.comp_apply, hweak] using
        (tendsto_const_nhds (x := ι h)).inner (𝕜 := ℂ) (A.continuous.continuousAt.tendsto.comp hv)
    have he (t : H) : ⟪t, A v⟫_ℂ = ⟪t, J.adjoint w⟫_ℂ := by
      have hclosed : IsClosed {t : H | ⟪t, A v⟫_ℂ = ⟪t, J.adjoint w⟫_ℂ} :=
        isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
      have hsubset : Set.range ι ⊆ {t : H | ⟪t, A v⟫_ℂ = ⟪t, J.adjoint w⟫_ℂ} := by
        rintro _ ⟨h, rfl⟩
        exact hev h
      exact closure_minimal hsubset hclosed (hι t)
    have hAw : A v = J.adjoint w := by
      have hz := he (A v - J.adjoint w)
      have hzero : ⟪A v - J.adjoint w, A v - J.adjoint w⟫_ℂ = 0 := by
        rw [inner_sub_right, hz, sub_self]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
    change J (I (J.adjoint w)) = u
    rw [← hAw, hIA, hu']
  · intro hu
    let v := I (J.adjoint w)
    have hAv : A v = J.adjoint w := hAI _
    obtain ⟨x, hx, hxv⟩ := mem_closure_iff_seq_limit.mp (hι v)
    choose f hf using hx
    have hv : Tendsto (ι ∘ f) atTop (𝓝 v) := by
      have heq : ι ∘ f = x := funext hf
      rwa [heq]
    refine ⟨f, ?_, hv.cauchySeq, fun h ↦ ?_⟩
    · rw [← hu]
      exact J.continuous.continuousAt.tendsto.comp hv
    · have ht := (tendsto_const_nhds (x := ι h)).inner (𝕜 := ℂ)
        (A.continuous.continuousAt.tendsto.comp hv)
      simpa only [hAv, ContinuousLinearMap.adjoint_inner_right, hweak, Function.comp_apply]
        using ht

private theorem weak_inverse_of_energy
    {S E : Type*} [AddCommGroup S] [Module ℂ S]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (b : PreInnerProductSpace.Core ℂ S) (j d : S →ₗ[ℂ] E)
    {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ f, ‖d f‖ ^ 2 ≤ C ^ 2 * (b.inner f f).re)
    (hc : ∀ B : ℝ, TotallyBounded (j '' {f : S | ‖j f‖ ≤ B ∧ (b.inner f f).re ≤ B})) :
    ∃ R : E →L[ℂ] E, IsCompactOperator R ∧ ∀ u w : E,
      (∃ f : ℕ → S,
        Tendsto (fun k ↦ j (f k)) atTop (𝓝 u) ∧
        (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N, ∀ l ≥ N,
          (b.inner (f k - f l) (f k - f l)).re < ε) ∧
        ∀ h : S, Tendsto (fun k ↦
          b.inner h (f k) + (((C+1)^2 : ℝ) : ℂ) * ⟪j h, j (f k)⟫_ℂ -
            ⟪j h, d (f k)⟫_ℂ) atTop (𝓝 ⟪j h, w⟫_ℂ)) ↔ R w = u := by
  let c : ℝ := C + 1
  have hcp : 0 < c := by dsimp [c]; linarith
  let a : ℂ := ((c^2 : ℝ) : ℂ)
  let B : PreInnerProductSpace.Core ℂ S :=
    { inner := fun h f ↦ b.inner h f + a * ⟪j h, j f⟫_ℂ
      conj_inner_symm := by
        intro x y
        change starRingEnd ℂ (b.inner y x + a * ⟪j y, j x⟫_ℂ) = _
        rw [map_add, map_mul, b.conj_inner_symm, inner_conj_symm, Complex.conj_ofReal]
      re_inner_nonneg := by
        intro f
        have hb : 0 ≤ (b.inner f f).re := b.re_inner_nonneg f
        change 0 ≤ (b.inner f f + a * ⟪j f, j f⟫_ℂ).re
        rw [Complex.add_re, Complex.mul_re]
        simp only [a, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        change 0 ≤ (b.inner f f).re + c^2 * RCLike.re ⟪j f, j f⟫_ℂ
        rw [← norm_sq_eq_re_inner]
        exact add_nonneg hb (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      add_left := by
        intro x y z
        rw [b.add_left, map_add, inner_add_left, mul_add]
        abel
      smul_left := by
        intro x y r
        rw [b.smul_left, map_smul, inner_smul_left]
        change _ = starRingEnd ℂ r * _
        ring }
  letI : PreInnerProductSpace.Core ℂ S := B
  letI : SeminormedAddCommGroup S := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
  letI : InnerProductSpace ℂ S := InnerProductSpace.ofCore B
  have hs (f : S) : ‖f‖ ^ 2 = (b.inner f f).re + c^2 * ‖j f‖^2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    change (b.inner f f + a * ⟪j f, j f⟫_ℂ).re = _
    rw [Complex.add_re, Complex.mul_re]
    simp only [a, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change (b.inner f f).re + c^2 * RCLike.re ⟪j f, j f⟫_ℂ = _
    rw [← norm_sq_eq_re_inner]
  have hj_bound (f : S) : ‖j f‖ ≤ c⁻¹ * ‖f‖ := by
    have hb : 0 ≤ (b.inner f f).re := b.re_inner_nonneg f
    rw [inv_mul_eq_div, le_div_iff₀ hcp, ← sq_le_sq₀ (by positivity) (norm_nonneg f), mul_pow, mul_comm]
    linarith [hs f]
  have hd_bound (f : S) : ‖d f‖ ≤ C * ‖f‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow]
    exact (hd f).trans (mul_le_mul_of_nonneg_left (by rw [hs]; exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))) (sq_nonneg C))
  let j₀ := j.mkContinuous c⁻¹ hj_bound
  let d₀ := d.mkContinuous C hd_bound
  let H := Completion S
  let ι : S →L[ℂ] H := Completion.toComplL
  have hι : DenseRange ι := Completion.denseRange_coe
  have huι : IsUniformInducing ι := Completion.isUniformInducing_coe S
  have hι_norm (f : S) : ‖ι f‖ = ‖f‖ := Completion.norm_coe f
  let J := j₀.extend ι
  let D := d₀.extend ι
  have hJ (f : S) : J (ι f) = j f := j₀.extend_eq hι huι f
  have hD (f : S) : D (ι f) = d f := d₀.extend_eq hι huι f
  have hNJ : ‖J‖ ≤ c⁻¹ := ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (fun v ↦ hι.induction_on v (isClosed_le (by fun_prop) (by fun_prop))
      (fun f ↦ by simpa only [hJ, hι_norm] using hj_bound f))
  have hND : ‖D‖ ≤ C := ContinuousLinearMap.opNorm_le_bound _ hC
    (fun v ↦ hι.induction_on v (isClosed_le (by fun_prop) (by fun_prop))
      (fun f ↦ by simpa only [hD, hι_norm] using hd_bound f))
  have hnorm : ‖J‖ * ‖D‖ < 1 := by
    refine (mul_le_mul hNJ hND D.opNorm_nonneg (inv_nonneg.mpr hcp.le)).trans_lt ?_
    rw [inv_mul_eq_div, div_lt_one hcp]
    dsimp [c]
    linarith
  let K := closure (j '' {f : S | ‖j f‖ ≤ max c⁻¹ 1 ∧
    (b.inner f f).re ≤ max c⁻¹ 1})
  have hK : IsCompact K := (hc (max c⁻¹ 1)).closure.isCompact_of_isClosed isClosed_closure
  have Jmem (v : H) (hv : v ∈ Metric.ball 0 1) : J v ∈ K := by
    have hp : IsClosed {v : H | v ∈ Metric.ball 0 1 → J v ∈ K} := by
      have he : {v : H | v ∈ Metric.ball 0 1 → J v ∈ K} =
          (Metric.ball 0 1)ᶜ ∪ J ⁻¹' K := by ext x; simp [imp_iff_not_or]
      rw [he]
      exact Metric.isOpen_ball.isClosed_compl.union (hK.isClosed.preimage J.continuous)
    apply (hι.induction_on v hp ?_ : v ∈ {v : H | v ∈ Metric.ball 0 1 → J v ∈ K}) hv
    intro f hf
    have hnf : ‖f‖ < 1 := by
      simpa only [Metric.mem_ball, dist_zero_right, hι_norm] using hf
    rw [hJ]
    apply subset_closure
    refine ⟨f, ⟨?_, ?_⟩, rfl⟩
    · exact (hj_bound f).trans ((mul_le_of_le_one_right (by positivity) hnf.le).trans
        (le_max_left _ _))
    · have hE : (b.inner f f).re ≤ ‖f‖^2 := by rw [hs]; exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      exact hE.trans (((sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hnf.le).trans
        (by simpa only [one_pow] using le_max_right c⁻¹ (1 : ℝ)))
  have hJc : IsCompactOperator J :=
    (isCompactOperator_iff_image_ball_subset_compact J.toLinearMap zero_lt_one).mpr
      ⟨K, hK, by
        intro p hp
        obtain ⟨v, hv, hvp⟩ := hp
        rw [← hvp]
        exact Jmem v hv⟩
  obtain ⟨R, hR, hchar⟩ := hilbert_weak_inverse ι hι J D hJc hnorm
  refine ⟨R, hR, fun u w ↦ (Iff.trans ?_ (hchar u w))⟩
  have hinner (f h : S) : ⟪ι h, ι f⟫_ℂ = b.inner h f + a * ⟪j h, j f⟫_ℂ :=
    Completion.inner_coe h f
  simp only [hJ, hD, hinner, a, c]
  apply exists_congr
  intro f
  apply and_congr_right
  intro hfu
  apply and_congr_left'
  have hjc := Metric.cauchySeq_iff.mp hfu.cauchySeq
  rw [Metric.cauchySeq_iff]
  simp only [Function.comp_apply, dist_eq_norm_sub, ← map_sub, hι_norm]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (ε^2 / 2) (by positivity)
    obtain ⟨L, hL⟩ := hjc ((ε / 2) / c) (by positivity)
    refine ⟨max N L, fun k hk l hl ↦ ?_⟩
    have he := hN k ((le_max_left _ _).trans hk) l ((le_max_left _ _).trans hl)
    have hj := hL k ((le_max_right _ _).trans hk) l ((le_max_right _ _).trans hl)
    rw [dist_eq_norm_sub, ← map_sub, lt_div_iff₀ hcp, mul_comm] at hj
    have hsq := (sq_lt_sq₀ (by positivity) (by positivity : 0 ≤ ε / 2)).mpr hj
    rw [mul_pow] at hsq
    apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
    rw [hs]
    nlinarith [sq_nonneg ε]
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (min 1 ε) (lt_min zero_lt_one hε)
    refine ⟨N, fun k hk l hl ↦ ?_⟩
    have hlt := hN k hk l hl
    have he₁ := hlt.trans_le (min_le_left _ _)
    have he₂ := hlt.trans_le (min_le_right _ _)
    have hsq : ‖f k - f l‖^2 < ε := by nlinarith [norm_nonneg (f k - f l)]
    rw [hs] at hsq
    exact lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hsq


private theorem finite_large_spectral_values {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (T : E →L[ℂ] E)
    (hT : IsCompactOperator T) {r : ℝ} (hr : 0 < r) :
    {a ∈ spectrum ℂ T | r ≤ ‖a‖}.Finite := by
  classical
  by_contra hn
  have hi : Set.Infinite {a ∈ spectrum ℂ T | r ≤ ‖a‖} := hn
  let σ := hi.natEmbedding
  let a : ℕ → ℂ := fun i ↦ σ i
  have ha : Function.Injective a := Subtype.coe_injective.comp σ.injective
  have ha_mem (i : ℕ) : a i ∈ spectrum ℂ T ∧ r ≤ ‖a i‖ := (σ i).property
  have ha_ne (i : ℕ) : a i ≠ 0 := by
    intro hz
    have := (ha_mem i).2
    rw [hz, norm_zero] at this
    linarith
  have hev (i : ℕ) :
      ∃ v : E, HasEigenvector (T : Module.End ℂ E) (a i) v :=
    ((hT.hasEigenvalue_iff_mem_spectrum (ha_ne i)).2 (ha_mem i).1).exists_hasEigenvector
  choose v hv using hev
  have hTv (i : ℕ) : T (v i) = a i • v i :=
    Module.End.mem_eigenspace_iff.mp (hv i).1
  have hv_ind : LinearIndependent ℂ v :=
    Module.End.eigenvectors_linearIndependent' (T : Module.End ℂ E) a ha v hv
  let q : ℕ → E := gramSchmidt ℂ v
  let e : ℕ → E := gramSchmidtNormed ℂ v
  let V (n : ℕ) : Submodule ℂ E := Submodule.span ℂ (v '' Set.Iio n)
  have hnorm (i : ℕ) : ‖e i‖ = 1 := gramSchmidtNormed_unit_length i hv_ind
  have hq_mem (n i : ℕ) (hi : i < n) : q i ∈ V n := by
    refine Submodule.span_mono ?_ (gramSchmidt_mem_span ℂ v (le_refl i))
    exact Set.image_mono fun j hj ↦ lt_of_le_of_lt hj hi
  have diff_mem (n : ℕ) : v n - q n ∈ V n := by
    nth_rw 1 [gramSchmidt_def'' ℂ v n]
    rw [add_sub_cancel_left]
    exact Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ _ (hq_mem n i (Finset.mem_Iio.mp hi))
  have h_invariant (n : ℕ) {x : E} (hx : x ∈ V n) : T x ∈ V n := by
    change x ∈ Submodule.span ℂ (v '' Set.Iio n) at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      rw [hTv]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem _ hi))
    | zero => simpa using (V n).zero_mem
    | add x y _ _ hx hy => simpa using (V n).add_mem hx hy
    | smul c x _ hx => simpa using (V n).smul_mem c hx
  have h_orth (n : ℕ) {x : E} (hx : x ∈ V n) : ⟪e n, x⟫_ℂ = 0 := by
    change x ∈ Submodule.span ℂ (v '' Set.Iio n) at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      simp [e, gramSchmidtNormed, inner_smul_left, gramSchmidt_inv_triangular ℂ v hi]
    | zero => simp
    | add x y _ _ hx hy => simp [inner_add_right, hx, hy]
    | smul c x _ hx => simp [inner_smul_right, hx]
  have h_tri (n : ℕ) : T (e n) - a n • e n ∈ V n := by
    have h₁ : T (q n) - a n • q n ∈ V n := by
      have hh := (V n).sub_mem ((V n).smul_mem (a n) (diff_mem n))
        (h_invariant n (diff_mem n))
      convert hh using 1
      rw [map_sub, hTv, smul_sub]
      abel
    change T ((‖q n‖ : ℂ)⁻¹ • q n) - a n • ((‖q n‖ : ℂ)⁻¹ • q n) ∈ V n
    rw [map_smul, smul_comm (a n), ← smul_sub]
    exact (V n).smul_mem _ h₁
  have hdiag (n : ℕ) : ⟪e n, T (e n)⟫_ℂ = a n := by
    have hd := h_orth n (h_tri n)
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm,
      RCLike.ofReal_one, one_pow, mul_one, sub_eq_zero] at hd
    exact hd
  have hsep {m n : ℕ} (hmn : m < n) : r ≤ dist (T (e n)) (T (e m)) := by
    have hm : e m ∈ V n := (V n).smul_mem _ (hq_mem n m hmn)
    have hz := h_orth n (h_invariant n hm)
    have hbound := norm_inner_le_norm (𝕜 := ℂ) (e n) (T (e n) - T (e m))
    rw [inner_sub_right, hdiag, hz, sub_zero, hnorm, one_mul] at hbound
    rw [dist_eq_norm_sub]
    exact (ha_mem n).2.trans hbound
  obtain ⟨K, hK, hTK⟩ := hT.image_closedBall_subset_compact 1
  obtain ⟨y, _, φ, hφ, ht⟩ := hK.tendsto_subseq
    (x := fun i ↦ T (e i)) (fun i ↦ hTK ⟨e i, by simp [Metric.mem_closedBall, hnorm], rfl⟩)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq r hr
  exact (not_lt_of_ge (hsep (hφ (Nat.lt_succ_self N))))
    (hN (N + 1) (Nat.le_succ N) N le_rfl)

section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold 𝓘(ℝ, Model n) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  (g : Metric n M) (μ : Measure M) [IsFiniteMeasure μ]
  (X : (x : M) → TangentSpace 𝓘(ℝ, Model n) x)

local instance smoothComplexSMul : SMul ℂ (SmoothFun n M) where
  smul c f := ⟨fun x ↦ c * f x, (((ContinuousLinearMap.lsmul ℝ ℂ) c).contMDiff.comp f.contMDiff)⟩

local instance smoothComplexModule : Module ℂ (SmoothFun n M) :=
  Function.Injective.module ℂ ContMDiffMap.coeFnAddMonoidHom
    ContMDiffMap.coe_injective (fun _ _ ↦ rfl)

private theorem differential_add (f h : SmoothFun n M) (x : M) :
    differential (n := n) (f + h) x = differential (n := n) f x + differential (n := n) h x := by
  exact mfderiv_add (f.contMDiff.mdifferentiable (by simp) x)
    (h.contMDiff.mdifferentiable (by simp) x)

private theorem differential_smul (c : ℂ) (f : SmoothFun n M) (x : M) :
    differential (n := n) (c • f) x = c • differential (n := n) f x := by
  let L : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.lsmul ℝ ℂ) c
  have h := L.hasFDerivAt.hasMFDerivAt.comp x
    (f.contMDiff.mdifferentiable (by simp) x).hasMFDerivAt
  exact h.mfderiv

private def metricMatrix (g : Metric n M) (x : M) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ g.inner x (EuclideanSpace.basisFun (Fin n) ℝ i)
    (EuclideanSpace.basisFun (Fin n) ℝ j)

private theorem metricMatrix_posDef (g : Metric n M) (x : M) :
    (metricMatrix g x).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    exact g.symm x _ _
  · intro v hv
    let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let V : Model n := WithLp.toLp 2 v
    have hV : V ≠ 0 := fun he ↦ hv (congrArg (WithLp.ofLp (p := 2)) he)
    have hp := g.pos x V hV
    have hVsum : ∑ i, v i • b i = V := b.sum_repr V
    let A : Model n →L[ℝ] Model n →L[ℝ] ℝ := g.inner x
    have hsum : (∑ i, ∑ j, v i * (v j * A (b i) (b j))) = A V V := by
      conv_rhs => rw [← hVsum]
      simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
      ring
    change 0 < A V V at hp
    rw [← hsum] at hp
    refine lt_of_lt_of_eq hp ?_
    simp only [metricMatrix, star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    change v i * (v j * A (b i) (b j)) = v i * (A (b i) (b j) * v j)
    ring

private theorem inverseForm_nonneg {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (v : Fin n → ℂ) :
    0 ≤ (∑ i, ∑ j, (H i j : ℂ) * v i * star (v j)).re := by
  have h₁ := hH.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ (v i).re)
  have h₂ := hH.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ (v i).im)
  have hsum :
      (∑ i, ∑ j, (H i j : ℂ) * v i * star (v j)).re =
        ∑ i, ∑ j, ((H i j : ℂ) * v i * star (v j)).re := by
    change Complex.reLm (∑ i, ∑ j, (H i j : ℂ) * v i * star (v j)) =
      ∑ i, ∑ j, Complex.reLm ((H i j : ℂ) * v i * star (v j))
    simp only [map_sum]
  rw [hsum]
  simp only [Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im, zero_mul, sub_zero, zero_add, mul_neg, sub_neg_eq_add]
  simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum] at h₁ h₂
  refine le_trans (add_nonneg h₁ h₂) (le_of_eq ?_)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  ring

private theorem energy_pointwise_nonneg (g : Metric n M) (f : M → ℂ) (x : M) :
    0 ≤ (differentialPairing g f f x).re :=
  inverseForm_nonneg (metricMatrix_posDef g x).inv _

private def modelDifferential (f : M → ℂ) (x : M) : Model n →L[ℝ] ℂ :=
  differential (n := n) f x

private theorem pairing_formula (g : Metric n M) (f h : M → ℂ) (x : M) :
    differentialPairing g f h x =
      ∑ i, ∑ j, (((metricMatrix g x)⁻¹ i j : ℝ) : ℂ) *
        modelDifferential (n := n) f x (EuclideanSpace.basisFun (Fin n) ℝ i) *
        star (modelDifferential (n := n) h x (EuclideanSpace.basisFun (Fin n) ℝ j)) := rfl

private theorem pairing_conj (g : Metric n M) (f h : M → ℂ) (x : M) :
    star (differentialPairing g f h x) = differentialPairing g h f x := by
  have hSym : (metricMatrix g x)⁻¹ |>.IsHermitian := (metricMatrix_posDef g x).inv.isHermitian
  simp_rw [pairing_formula, star_sum, star_mul, star_star, Complex.star_def, Complex.conj_ofReal]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij := congrFun (congrFun hSym.eq i) j
  change (metricMatrix g x)⁻¹ j i = (metricMatrix g x)⁻¹ i j at hij
  rw [hij]
  ring

private theorem pairing_add_right (g : Metric n M) (f h k : SmoothFun n M) (x : M) :
    differentialPairing g f (h + k : SmoothFun n M) x =
      differentialPairing g f h x + differentialPairing g f k x := by
  have hd : modelDifferential (n := n) (h + k : SmoothFun n M) x =
      modelDifferential (n := n) h x + modelDifferential (n := n) k x := differential_add h k x
  simp only [pairing_formula, hd, ContinuousLinearMap.add_apply, star_add, mul_add,
    Finset.sum_add_distrib]

private theorem pairing_smul_right (g : Metric n M) (c : ℂ) (f h : SmoothFun n M) (x : M) :
    differentialPairing g f (c • h : SmoothFun n M) x =
      star c * differentialPairing g f h x := by
  have hd : modelDifferential (n := n) (c • h : SmoothFun n M) x =
      c • modelDifferential (n := n) h x := differential_smul c h x
  simp only [pairing_formula, hd, ContinuousLinearMap.smul_apply, smul_eq_mul, star_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private theorem drift_continuous
    (X : ContMDiffSection 𝓘(ℝ, Model n) (Model n) ∞
      (fun x : M ↦ TangentSpace 𝓘(ℝ, Model n) x)) (f : SmoothFun n M) :
    Continuous (fun x ↦ differential (n := n) f x (X x)) := by
  have hX : Continuous fun x : M ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, Model n) M) :=
    X.contMDiff.continuous
  have hf := f.contMDiff.continuous_tangentMap (by simp)
  exact continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).continuous.comp
    (hf.comp hX))

private def basisMetric (g : Metric n M) (x : M)
    (b : Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, Model n) x)) :
    Matrix (Fin n) (Fin n) ℝ := fun i j ↦ g.inner x (b i) (b j)

private theorem basisMetric_mul (g : Metric n M) (x : M)
    (b : Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, Model n) x))
    (v w : TangentSpace 𝓘(ℝ, Model n) x) :
    g.inner x v w = (fun i ↦ b.repr v i) ⬝ᵥ (basisMetric g x b *ᵥ fun i ↦ b.repr w i) := by
  conv_lhs =>
    rw [← b.sum_repr v, ← b.sum_repr w]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, dotProduct, Matrix.mulVec,
    basisMetric, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private theorem basisMetric_pos (g : Metric n M) (x : M)
    (b : Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, Model n) x)) :
    (basisMetric g x b).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    exact g.symm x _ _
  · intro a ha
    let v := ∑ i, a i • b i
    have hv : (fun i ↦ b.repr v i) = a := by
      ext i
      simp [v, map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
        Basis.repr_self, Finsupp.single_apply, mul_ite]
    have hv0 : v ≠ 0 := by
      intro h
      apply ha
      rw [← hv, h]
      ext i
      simp
    simpa only [basisMetric_mul g x b v v, hv, star_trivial] using g.pos x v hv0

private theorem exists_covector_representer (g : Metric n M) (x : M)
    (b : Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, Model n) x))
    (p : TangentSpace 𝓘(ℝ, Model n) x →ₗ[ℝ] ℝ) :
    ∃ v, (∀ w, g.inner x w v = p w) ∧
      (fun i ↦ b.repr v i) = (basisMetric g x b)⁻¹ *ᵥ fun i ↦ p (b i) := by
  let G := basisMetric g x b
  let a := G⁻¹ *ᵥ fun i ↦ p (b i)
  let v := ∑ i, a i • b i
  have hv : (fun i ↦ b.repr v i) = a := by
    ext i
    simp [v, map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      Basis.repr_self, Finsupp.single_apply, mul_ite]
  refine ⟨v, fun w ↦ ?_, hv⟩
  rw [basisMetric_mul g x b w v, hv]
  change (fun i ↦ b.repr w i) ⬝ᵥ (G *ᵥ (G⁻¹ *ᵥ fun i ↦ p (b i))) = p w
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (basisMetric_pos g x b).isUnit),
    Matrix.one_mulVec]
  calc
    _ = p (∑ i, (b.repr w i) • b i) := by simp only [dotProduct, map_sum, map_smul, smul_eq_mul]
    _ = p w := congrArg p (b.sum_repr w)

private theorem representer_unique (g : Metric n M) (x : M) {v w : TangentSpace 𝓘(ℝ, Model n) x}
    (h : ∀ t, g.inner x t v = g.inner x t w) : v = w := by
  apply sub_eq_zero.mp
  by_contra hn
  have hp := g.pos x (v-w) hn
  rw [map_sub, h] at hp
  exact (lt_irrefl _ (by simpa only [sub_self] using hp))

private theorem covector_pairing (g : Metric n M) (x : M)
    (b : Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, Model n) x))
    (p q : TangentSpace 𝓘(ℝ, Model n) x →ₗ[ℝ] ℝ) (v : TangentSpace 𝓘(ℝ, Model n) x)
    (hv : ∀ w, g.inner x w v = q w) :
    (∑ i, ∑ j, (basisMetric g x b)⁻¹ i j * p (b i) * q (b j)) = p v := by
  obtain ⟨u, hu, hb⟩ := exists_covector_representer g x b q
  have he := representer_unique g x (fun t ↦ (hv t).trans (hu t).symm)
  rw [he]
  conv_rhs => rw [← b.sum_repr u]
  simp only [map_sum, map_smul, smul_eq_mul]
  change (∑ i, ∑ j, (basisMetric g x b)⁻¹ i j * p (b i) * q (b j)) =
    ∑ i, (fun j ↦ b.repr u j) i * p (b i)
  rw [hb]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring


private def reCovector (p : Model n →L[ℝ] ℂ) : Model n →ₗ[ℝ] ℝ :=
  Complex.reLm.comp p.toLinearMap

private def imCovector (p : Model n →L[ℝ] ℂ) : Model n →ₗ[ℝ] ℝ :=
  Complex.imLm.comp p.toLinearMap

private def complexBasisPairing (g : Metric n M) (x : M)
    (b : Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, Model n) x)) (p q : Model n →L[ℝ] ℂ) : ℂ :=
  ∑ i, ∑ j, ((basisMetric g x b)⁻¹ i j : ℂ) * p (b i) * star (q (b j))

private theorem complexBasisPairing_representer (g : Metric n M) (x : M)
    (b : Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, Model n) x)) (p q : Model n →L[ℝ] ℂ)
    (v w : TangentSpace 𝓘(ℝ, Model n) x)
    (hv : ∀ t, g.inner x t v = reCovector q t)
    (hw : ∀ t, g.inner x t w = imCovector q t) :
    complexBasisPairing g x b p q = p v - Complex.I * p w := by
  have hrr := covector_pairing g x b (reCovector p) (reCovector q) v hv
  have hii := covector_pairing g x b (imCovector p) (imCovector q) w hw
  have hir := covector_pairing g x b (imCovector p) (reCovector q) v hv
  have hri := covector_pairing g x b (reCovector p) (imCovector q) w hw
  have hsplit (a : ℝ) (z t : ℂ) :
      (↑a : ℂ) * z * star t =
        (↑(a * z.re * t.re) : ℂ) + (↑(a * z.im * t.im) : ℂ) +
          Complex.I * ((↑(a * z.im * t.re) : ℂ) - (↑(a * z.re * t.im) : ℂ)) := by
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im] <;> ring
  simp only [complexBasisPairing, hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Complex.ofReal_sum]
  change (∑ i, ∑ j, (basisMetric g x b)⁻¹ i j * (p (b i)).re * (q (b j)).re) = (p v).re at hrr
  change (∑ i, ∑ j, (basisMetric g x b)⁻¹ i j * (p (b i)).im * (q (b j)).im) = (p w).im at hii
  change (∑ i, ∑ j, (basisMetric g x b)⁻¹ i j * (p (b i)).im * (q (b j)).re) = (p v).im at hir
  change (∑ i, ∑ j, (basisMetric g x b)⁻¹ i j * (p (b i)).re * (q (b j)).im) = (p w).re at hri
  rw [hrr, hii, hir, hri]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im] <;> ring

private theorem complexBasisPairing_independent (g : Metric n M) (x : M)
    (b c : Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, Model n) x)) (p q : Model n →L[ℝ] ℂ) :
    complexBasisPairing g x b p q = complexBasisPairing g x c p q := by
  obtain ⟨v, hv, _⟩ := exists_covector_representer g x b (reCovector q)
  obtain ⟨w, hw, _⟩ := exists_covector_representer g x b (imCovector q)
  rw [complexBasisPairing_representer g x b p q v w hv hw,
    complexBasisPairing_representer g x c p q v w hv hw]

private theorem differentialPairing_in_basis (g : Metric n M) (x : M)
    (b : Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, Model n) x)) (f h : M → ℂ) :
    differentialPairing g f h x = complexBasisPairing g x b (modelDifferential f x)
      (modelDifferential h x) :=
  complexBasisPairing_independent g x (EuclideanSpace.basisFun (Fin n) ℝ).toBasis b _ _

private theorem pointwise_drift_bound (g : Metric n M) (x : M) (f : M → ℂ)
    (X : TangentSpace 𝓘(ℝ, Model n) x) :
    ‖differential (n := n) f x X‖ ^ 2 ≤ g.inner x X X * (differentialPairing g f f x).re := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let p := modelDifferential (n := n) f x
  obtain ⟨v, hv, _⟩ := exists_covector_representer g x b (reCovector p)
  obtain ⟨w, hw, _⟩ := exists_covector_representer g x b (imCovector p)
  rw [differentialPairing_in_basis g x b f f, complexBasisPairing_representer g x b p p v w hv hw]
  change ‖p X‖ ^ 2 ≤ _
  have hre (t : Model n) : (p t).re = g.inner x t v := (hv t).symm
  have him (t : Model n) : (p t).im = g.inner x t w := (hw t).symm
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.mul_re]
  simp only [Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, sub_neg_eq_add]
  rw [hre X, him X, hre v, him w, mul_add]
  let G := g.toRiemannianMetric
  letI : NormedAddCommGroup (TangentSpace 𝓘(ℝ, Model n) x) :=
    (G.toCore x).toNormedAddCommGroupOfTopology (G.continuousAt x) (G.isVonNBounded x)
  letI : InnerProductSpace ℝ (TangentSpace 𝓘(ℝ, Model n) x) :=
    .ofCoreOfTopology (G.toCore x) (G.continuousAt x) (G.isVonNBounded x)
  exact add_le_add (real_inner_mul_inner_self_le (F := TangentSpace 𝓘(ℝ, Model n) x) X v)
    (real_inner_mul_inner_self_le (F := TangentSpace 𝓘(ℝ, Model n) x) X w)

private theorem pairing_continuous (g : Metric n M) (f h : SmoothFun n M) :
    Continuous (differentialPairing g f h) := by
  let V := fun x : M ↦ TangentSpace 𝓘(ℝ, Model n) x
  letI : RiemannianBundle V := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (Model n) V :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  rw [continuous_iff_continuousAt]
  intro x
  let e := trivializationAt (Model n) V x
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let W := e.localFrame b
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt (Model n) V x
  have hN : e.baseSet ∈ 𝓝 x := e.open_baseSet.mem_nhds hx
  have hW (i : Fin n) : ContinuousOn (fun y ↦ (⟨y, W i y⟩ : TangentBundle 𝓘(ℝ, Model n) M)) e.baseSet :=
    (e.contMDiffOn_localFrame_baseSet (I := 𝓘(ℝ, Model n)) ∞ b i).continuousOn
  let G : M → Matrix (Fin n) (Fin n) ℝ := fun y i j ↦ g.inner y (W i y) (W j y)
  have hG : ContinuousOn G e.baseSet :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ (hW i).inner_bundle (hW j)
  have he (y : M) (hy : y ∈ e.baseSet) : G y = basisMetric g y (e.basisAt b hy) := by
    ext i j
    simp only [G, W, basisMetric, e.localFrame_apply_of_mem_baseSet b hy]
  have hdet : (G x).det ≠ 0 := by
    rw [he x hx]
    exact (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (basisMetric_pos g x _).isUnit))
  have hGi : ContinuousAt (fun y ↦ (G y)⁻¹) x := by
    apply (continuousAt_matrix_inv (G x) ?_).comp (hG x hx |>.continuousAt hN)
    simpa only [Ring.inverse_eq_inv'] using (continuousAt_inv₀ hdet)
  have hd (u : SmoothFun n M) (i : Fin n) :
      ContinuousOn (fun y ↦ modelDifferential u y (W i y)) e.baseSet := by
    have hu := u.contMDiff.continuous_tangentMap (by simp)
    exact continuous_snd.comp_continuousOn
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).continuous.comp_continuousOn
        (hu.comp_continuousOn (hW i)))
  have hF : ContinuousAt (fun y ↦ ∑ i, ∑ j, (↑((G y)⁻¹ i j) : ℂ) *
      modelDifferential f y (W i y) * star (modelDifferential h y (W j y))) x := by
    apply tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ ?_
    exact ((Complex.continuous_ofReal.continuousAt.comp
      (((continuous_apply j).comp (continuous_apply i)).continuousAt.comp hGi)).mul
      ((hd f i x hx).continuousAt hN)).mul ((hd h j x hx).continuousAt hN).star
  apply hF.congr
  filter_upwards [hN] with y hy
  rw [differentialPairing_in_basis g y (e.basisAt b hy), complexBasisPairing, he y hy]
  simp only [W, e.localFrame_apply_of_mem_baseSet b hy]


private def chartTangent (a : M) (z : Model n) :
    Model n →L[ℝ] TangentSpace 𝓘(ℝ, Model n) ((extChartAt 𝓘(ℝ, Model n) a).symm z) :=
  mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) (extChartAt 𝓘(ℝ, Model n) a).symm z

private theorem chartTangent_continuous (a : M) :
    ContinuousOn (fun p : Model n × Model n ↦
      (⟨(extChartAt 𝓘(ℝ, Model n) a).symm p.1, chartTangent a p.1 p.2⟩ :
        TangentBundle 𝓘(ℝ, Model n) M))
      ((extChartAt 𝓘(ℝ, Model n) a).target ×ˢ univ) := by
  let I := 𝓘(ℝ, Model n)
  let e := extChartAt I a
  have he := isOpen_extChartAt_target (I := I) a
  have hc := contMDiffOn_extChartAt_symm (I := I) (n := ∞) a
  have hu := he.uniqueMDiffOn (I := I)
  let H := (tangentBundleModelSpaceHomeomorph I).symm
  have h := (hc.continuousOn_tangentMapWithin (by simp) hu).comp
    H.continuous.continuousOn (show MapsTo H (e.target ×ˢ univ) _ from fun p hp ↦ hp.1)
  refine h.congr fun p hp ↦ ?_
  have hp' : p.1 ∈ e.target := hp.1
  have hd := (hc p.1 hp').contMDiffAt (he.mem_nhds hp')
  have hder := mfderivWithin_eq_mfderiv (hu p.1 hp') (hd.mdifferentiableAt (by simp))
  change (⟨e.symm p.1, chartTangent a p.1 p.2⟩ : TangentBundle I M) =
    ⟨e.symm p.1, (mfderivWithin I I e.symm e.target p.1) p.2⟩
  rw [hder]
  rfl

private theorem chartPair_continuous (g : Metric n M) (a : M) :
    ContinuousOn (fun p : Model n × (Model n × Model n) ↦
      g.inner ((extChartAt 𝓘(ℝ, Model n) a).symm p.1)
        (chartTangent a p.1 p.2.1) (chartTangent a p.1 p.2.2))
      ((extChartAt 𝓘(ℝ, Model n) a).target ×ˢ univ) := by
  let V := fun x : M ↦ TangentSpace 𝓘(ℝ, Model n) x
  letI : RiemannianBundle V := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (Model n) V :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  let T := (extChartAt 𝓘(ℝ, Model n) a).target ×ˢ
    (univ : Set (Model n × Model n))
  let u : Model n × (Model n × Model n) → Model n × Model n :=
    fun p ↦ (p.1, p.2.1)
  let v : Model n × (Model n × Model n) → Model n × Model n :=
    fun p ↦ (p.1, p.2.2)
  have hu : Continuous u := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hv : Continuous v := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have hu' : MapsTo u T ((extChartAt 𝓘(ℝ, Model n) a).target ×ˢ univ) :=
    fun _ hp ↦ ⟨hp.1, mem_univ _⟩
  have hv' : MapsTo v T ((extChartAt 𝓘(ℝ, Model n) a).target ×ˢ univ) :=
    fun _ hp ↦ ⟨hp.1, mem_univ _⟩
  have hU := (chartTangent_continuous a).comp hu.continuousOn hu'
  have hV := (chartTangent_continuous a).comp hv.continuousOn hv'
  exact hU.inner_bundle hV

set_option maxHeartbeats 1600000 in
private theorem chartMetric_continuous (g : Metric n M) (a : M) :
    ContinuousOn (chartMetric g a) (extChartAt 𝓘(ℝ, Model n) a).target := by
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let u : Model n → Model n × (Model n × Model n) := fun z ↦ (z, b i, b j)
  have hu : Continuous u := continuous_id.prodMk continuous_const
  have hu' : MapsTo u (extChartAt 𝓘(ℝ, Model n) a).target
      ((extChartAt 𝓘(ℝ, Model n) a).target ×ˢ univ) :=
    fun _ hz ↦ ⟨hz, mem_univ _⟩
  have hp := (chartPair_continuous g a).comp hu.continuousOn hu'
  refine hp.congr (fun z _ ↦ ?_)
  rfl

private theorem chartMetric_posDef (g : Metric n M) (a : M) {z : Model n}
    (hz : z ∈ (extChartAt 𝓘(ℝ, Model n) a).target) : (chartMetric g a z).PosDef := by
  obtain ⟨E, hE⟩ := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, Model n)) hz
  have hE' : (E : TangentSpace 𝓘(ℝ, Model n) z →L[ℝ] _) = chartTangent a z := by
    simpa [chartTangent, mfderivWithin_univ] using hE
  let b : Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, Model n) z) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have H : chartMetric g a z = basisMetric g _ (b.map E.toLinearEquiv) := by
    ext i j
    change g.inner _ (chartTangent a z _) (chartTangent a z _) =
      g.inner _ (E _) (E _)
    rw [← hE']
    rfl
  rw [H]
  exact basisMetric_pos g _ _

private def chartDensity (g : Metric n M) (a : M) (z : Model n) : ℝ :=
  Real.sqrt (chartMetric g a z).det

private theorem chartDensity_continuous (g : Metric n M) (a : M) :
    ContinuousOn (chartDensity g a) (extChartAt 𝓘(ℝ, Model n) a).target :=
  Real.continuous_sqrt.comp_continuousOn
    ((continuous_id.matrix_det).comp_continuousOn (chartMetric_continuous g a))

private theorem chartDensity_bounds (g : Metric n M) (a : M)
    {D : Set (Model n)} (hD : IsCompact D) (hne : D.Nonempty)
    (hsub : D ⊆ (extChartAt 𝓘(ℝ, Model n) a).target) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ z ∈ D, c ≤ chartDensity g a z ∧ chartDensity g a z ≤ C := by
  have hd := (chartDensity_continuous g a).mono hsub
  obtain ⟨z, hz, hmin⟩ := hD.exists_isMinOn hne hd
  obtain ⟨w, hw, hmax⟩ := hD.exists_isMaxOn hne hd
  exact ⟨_, _, Real.sqrt_pos.2 (chartMetric_posDef g a (hsub hz)).det_pos,
    Real.sqrt_nonneg _, fun u hu ↦ ⟨hmin hu, hmax hu⟩⟩

set_option maxHeartbeats 1200000 in
private theorem chartVector_bound (g : Metric n M) (a : M)
    {D : Set (Model n)} (hD : IsCompact D)
    (hsub : D ⊆ (extChartAt 𝓘(ℝ, Model n) a).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ D, ∀ v : Model n, ‖v‖ ≤ 1 →
      g.inner ((extChartAt 𝓘(ℝ, Model n) a).symm z)
        (chartTangent a z v) (chartTangent a z v) ≤ C := by
  let e := extChartAt 𝓘(ℝ, Model n) a
  let Q : Model n × (Model n × Model n) → ℝ := fun p ↦
    g.inner (e.symm p.1) (chartTangent a p.1 p.2.1) (chartTangent a p.1 p.2.2)
  let B : Set (Model n) := Metric.closedBall 0 1
  let T : Set (Model n × (Model n × Model n)) := D ×ˢ (B ×ˢ B)
  have hB : IsCompact B := isCompact_closedBall _ _
  have hT : IsCompact T := hD.prod (hB.prod hB)
  have hQT : ContinuousOn Q T := (chartPair_continuous g a).mono
    (show T ⊆ e.target ×ˢ univ from fun _ hp ↦ ⟨hsub hp.1, mem_univ _⟩)
  have hbdd : BddAbove (Q '' T) := (hT.image_of_continuousOn hQT).bddAbove
  obtain ⟨U, hU⟩ := hbdd
  refine ⟨max U 0, le_max_right U 0, fun z hz v hv ↦ ?_⟩
  have hvB : v ∈ B := by
    change dist v (0 : Model n) ≤ 1
    rwa [dist_zero_right]
  have hmem : (z, v, v) ∈ T := ⟨hz, hvB, hvB⟩
  have h : Q (z, v, v) ≤ U := hU (mem_image_of_mem Q hmem)
  exact h.trans (le_max_left U 0)

set_option maxHeartbeats 1000000 in
private theorem chartFunction_fderiv (a : M) (f : SmoothFun n M) {z : Model n}
    (hz : z ∈ (extChartAt 𝓘(ℝ, Model n) a).target) :
    fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, Model n) a).symm) z =
      (differential f ((extChartAt 𝓘(ℝ, Model n) a).symm z)).comp (chartTangent a z) := by
  let I := 𝓘(ℝ, Model n)
  let e := extChartAt I a
  have hd : ContMDiffAt I I ∞ e.symm z :=
    ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) a) z hz).contMDiffAt
      ((isOpen_extChartAt_target (I := I) a).mem_nhds hz)
  have hf' : MDifferentiableAt I 𝓘(ℝ, ℂ) f (e.symm z) :=
    f.contMDiff.mdifferentiable (by simp) _
  have hder := mfderiv_comp z hf' (hd.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hder
  exact hder

set_option maxHeartbeats 1000000 in
private theorem chartDifferential_bound (g : Metric n M) (a : M)
    {D : Set (Model n)} (hD : IsCompact D)
    (hsub : D ⊆ (extChartAt 𝓘(ℝ, Model n) a).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : SmoothFun n M), ∀ z ∈ D,
      ‖fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, Model n) a).symm) z‖ ^ 2 ≤
        C * (differentialPairing g f f ((extChartAt 𝓘(ℝ, Model n) a).symm z)).re := by
  obtain ⟨C, hC, hG⟩ := chartVector_bound g a hD hsub
  refine ⟨C, hC, fun f z hz ↦ ?_⟩
  let x := (extChartAt 𝓘(ℝ, Model n) a).symm z
  have hP := energy_pointwise_nonneg g f x
  have hn : 0 ≤ C * (differentialPairing g f f x).re := mul_nonneg hC hP
  rw [← Real.sq_sqrt hn, chartFunction_fderiv a f (hsub hz)]
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (Real.sqrt_nonneg _)
  intro v hv
  change ‖differential f x (chartTangent a z v)‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt hn]
  exact (pointwise_drift_bound g x f (chartTangent a z v)).trans
    (mul_le_mul_of_nonneg_right (hG z hz v hv.le) hP)

private def chartPatch (a : M) (T : Set (Model n)) : Set M :=
  (extChartAt 𝓘(ℝ, Model n) a).source ∩ (extChartAt 𝓘(ℝ, Model n) a) ⁻¹' T

private theorem chartPatch_compact (a : M) {T : Set (Model n)}
    (hT : IsCompact T) (hsub : T ⊆ (extChartAt 𝓘(ℝ, Model n) a).target) :
    IsCompact (chartPatch a T) := by
  have he := (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, Model n)) (n := ∞) a).continuousOn
  let e := extChartAt 𝓘(ℝ, Model n) a
  have h : chartPatch a T = e.symm '' T := by
    ext x
    constructor
    · rintro ⟨hx, hxT⟩
      exact ⟨e x, hxT, e.left_inv hx⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨e.map_target (hsub hz), by change e (e.symm z) ∈ T; rwa [e.right_inv (hsub hz)]⟩
  rw [h]
  exact hT.image_of_continuousOn (he.mono hsub)

set_option maxHeartbeats 1600000 in
private theorem chartPatch_lintegral [T2Space M] (g : Metric n M) (μ : Measure M)
    (hμ : IsRiemannianVolume g μ) (a : M) {T : Set (Model n)}
    (hT : IsCompact T) (hsub : T ⊆ (extChartAt 𝓘(ℝ, Model n) a).target)
    (H : M → ℝ≥0∞) (hH : Continuous H) :
    (∫⁻ x in chartPatch a T, H x ∂μ) =
      ∫⁻ z in T, ENNReal.ofReal (chartDensity g a z) * H ((extChartAt 𝓘(ℝ, Model n) a).symm z) ∂volume := by
  let e := extChartAt 𝓘(ℝ, Model n) a
  let w := fun z ↦ ENNReal.ofReal (chartDensity g a z)
  let P := chartPatch a T
  have hTm := hT.isClosed.measurableSet
  have hPm := (chartPatch_compact a hT hsub).isClosed.measurableSet
  have he := (contMDiffOn_extChartAt (I := 𝓘(ℝ, Model n)) (n := ∞) (x := a)).continuousOn
  have hsource : MeasurableSet e.source :=
    (isOpen_extChartAt_source (I := 𝓘(ℝ, Model n)) a).measurableSet
  have he' : ContinuousOn e e.source := by simpa only [e, extChartAt_source] using he
  have hem : AEMeasurable e (μ.restrict e.source) := he'.aemeasurable hsource
  have hmap : Measure.map e (μ.restrict P) = (volume.restrict T).withDensity w := by
    have h := Measure.restrict_map_of_aemeasurable hem hTm
    rw [Measure.restrict_restrict₀' hsource.nullMeasurableSet, inter_comm] at h
    change (Measure.map e (μ.restrict e.source)).restrict T = Measure.map e (μ.restrict P) at h
    rw [← h, hμ a, Measure.restrict_restrict hTm, inter_eq_left.mpr hsub, restrict_withDensity hTm]
    rfl
  have hw : AEMeasurable w (volume.restrict T) :=
    (ENNReal.continuous_ofReal.comp_continuousOn ((chartDensity_continuous g a).mono hsub)).aemeasurable hTm
  have hgeom := (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, Model n)) (n := ∞) a).continuousOn
  have hHm : AEMeasurable (H ∘ e.symm) (Measure.map e (μ.restrict P)) := by
    rw [hmap]
    exact ((hH.comp_continuousOn (hgeom.mono hsub)).aemeasurable hTm).mono'
      (withDensity_absolutelyContinuous _ _)
  have heP : AEMeasurable e (μ.restrict P) := (he'.mono inter_subset_left).aemeasurable hPm
  calc
    _ = ∫⁻ x in P, H (e.symm (e x)) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hPm] with x hx
      rw [e.left_inv hx.1]
    _ = ∫⁻ z, (H ∘ e.symm) z ∂Measure.map e (μ.restrict P) := (lintegral_map' hHm heP).symm
    _ = _ := by
      rw [hmap, lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hw]
      · rfl
      · exact Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top


private theorem chartLIntegral_le [T2Space M] (g : Metric n M) (μ : Measure M)
    (hμ : IsRiemannianVolume g μ) (a : M) {D : Set (Model n)}
    (hD : IsCompact D) (hsub : D ⊆ (extChartAt 𝓘(ℝ, Model n) a).target)
    {c L : ℝ} (hc : 0 < c) (hlo : ∀ z ∈ D, c ≤ chartDensity g a z)
    (H : M → ℝ≥0∞) (hH : Continuous H) (hL : (∫⁻ x, H x ∂μ) ≤ ENNReal.ofReal L) :
    (∫⁻ z in D, H ((extChartAt 𝓘(ℝ, Model n) a).symm z) ∂volume) ≤ ENNReal.ofReal (L / c) := by
  rw [ENNReal.ofReal_div_of_pos hc, ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr hc)) (Or.inl ENNReal.ofReal_ne_top), mul_comm,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (lintegral_mono_ae ?_).trans
    ((chartPatch_lintegral g μ hμ a hD hsub H hH).ge.trans
      ((lintegral_mono' Measure.restrict_le_self le_rfl).trans hL))
  filter_upwards [ae_restrict_mem hD.isClosed.measurableSet] with z hz
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hlo z hz)) le_rfl

private def localizedSmooth (a : M) (b : ContDiffBump ((extChartAt 𝓘(ℝ, Model n) a) a))
    (f : SmoothFun n M) (z : Model n) : ℂ :=
  b z • f ((extChartAt 𝓘(ℝ, Model n) a).symm z)

private theorem localizedSmooth_support (a : M)
    (b : ContDiffBump ((extChartAt 𝓘(ℝ, Model n) a) a)) (f : SmoothFun n M) :
    tsupport (localizedSmooth a b f) ⊆
      Metric.closedBall ((extChartAt 𝓘(ℝ, Model n) a) a) b.rOut := by
  rw [← b.tsupport_eq]
  exact tsupport_smul_subset_left _ _

private theorem chartFunction_contDiff (a : M) (f : SmoothFun n M) :
    ContDiffOn ℝ 1 (f ∘ (extChartAt 𝓘(ℝ, Model n) a).symm)
      (extChartAt 𝓘(ℝ, Model n) a).target :=
  ((f.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm a)).of_le
    (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).contDiffOn

private theorem localizedSmooth_contDiff (a : M)
    (b : ContDiffBump ((extChartAt 𝓘(ℝ, Model n) a) a))
    (hb : Metric.closedBall ((extChartAt 𝓘(ℝ, Model n) a) a) b.rOut ⊆
      (extChartAt 𝓘(ℝ, Model n) a).target) (f : SmoothFun n M) :
    ContDiff ℝ 1 (localizedSmooth a b f) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  let e := extChartAt 𝓘(ℝ, Model n) a
  by_cases hz : z ∈ e.target
  · have h := b.contDiff.contDiffOn.smul (chartFunction_contDiff a f)
    exact (h z hz).contDiffAt ((isOpen_extChartAt_target a).mem_nhds hz)
  · have hs : z ∉ tsupport (localizedSmooth a b f) :=
      fun hz' ↦ hz (hb (localizedSmooth_support a b f hz'))
    rw [notMem_tsupport_iff_eventuallyEq] at hs
    exact contDiffAt_const.congr_of_eventuallyEq hs

private theorem lintegral_restrict_of_vanishes {E : Type*} [MeasurableSpace E]
    (ν : Measure E) {D : Set E} (hD : MeasurableSet D) {F : E → ℝ≥0∞}
    (hF : ∀ x ∉ D, F x = 0) :
    (∫⁻ x, F x ∂ν) = ∫⁻ x in D, F x ∂ν := by
  rw [← lintegral_indicator hD]
  congr 1
  funext x
  by_cases hx : x ∈ D
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx, hF x hx]

private theorem integral_norm_bound_from_local_square {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure E} {D : Set E}
    (hD : MeasurableSet D) (hνD : ν D ≠ ⊤) {F : E → ℂ} (hF : Continuous F)
    (hi : Integrable F ν) (hs : ∀ x ∉ D, F x = 0) {A : ℝ} (hA : 0 ≤ A)
    (hL : (∫⁻ x in D, ENNReal.ofReal (‖F x‖ ^ 2) ∂ν) ≤ ENNReal.ofReal A) :
    (∫ x, ‖F x‖ ∂ν) ≤ (ν D).toReal + A := by
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg hA)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hi.norm
    (Filter.Eventually.of_forall fun x ↦ norm_nonneg (F x))]
  rw [lintegral_restrict_of_vanishes ν hD (fun x hx ↦ by simp [hs x hx])]
  calc
    _ ≤ ∫⁻ x in D, (1 + ENNReal.ofReal (‖F x‖ ^ 2)) ∂ν := lintegral_mono fun x ↦ by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (‖F x‖ - 1)])
    _ = ν D + ∫⁻ x in D, ENNReal.ofReal (‖F x‖ ^ 2) ∂ν := by
      rw [lintegral_add_left measurable_const, lintegral_const, one_mul, Measure.restrict_apply_univ]
    _ ≤ _ := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hA, ENNReal.ofReal_toReal hνD]
      exact add_le_add le_rfl hL

set_option maxHeartbeats 1800000 in
private theorem localizedSmooth_fderiv_bound (g : Metric n M) (a : M)
    (b : ContDiffBump ((extChartAt 𝓘(ℝ, Model n) a) a))
    (hsub : Metric.closedBall ((extChartAt 𝓘(ℝ, Model n) a) a) b.rOut ⊆
      (extChartAt 𝓘(ℝ, Model n) a).target) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ (f : SmoothFun n M),
      ∀ z ∈ Metric.closedBall ((extChartAt 𝓘(ℝ, Model n) a) a) b.rOut,
      ‖fderiv ℝ (localizedSmooth a b f) z‖ ^ 2 ≤
        A * ‖f ((extChartAt 𝓘(ℝ, Model n) a).symm z)‖ ^ 2 +
        C * (differentialPairing g f f ((extChartAt 𝓘(ℝ, Model n) a).symm z)).re := by
  let e := extChartAt 𝓘(ℝ, Model n) a
  let D := Metric.closedBall (e a) b.rOut
  have hD : IsCompact D := isCompact_closedBall _ _
  obtain ⟨C, hC, hCd⟩ := chartDifferential_bound g a hD hsub
  have hbd : ContDiff ℝ 1 (b : Model n → ℝ) := b.contDiff
  have hc : Continuous (fun z ↦ ‖fderiv ℝ (b : Model n → ℝ) z‖) :=
    (hbd.continuous_fderiv (by simp)).norm
  obtain ⟨U, hU⟩ := (hD.image hc).bddAbove
  let A := max U 0
  have hA : 0 ≤ A := le_max_right _ _
  refine ⟨2 * A ^ 2, 2 * C, by positivity, by positivity, fun f z hz ↦ ?_⟩
  let q := f ∘ e.symm
  have hq : DifferentiableAt ℝ q z :=
    ((chartFunction_contDiff a f z (hsub hz)).contDiffAt
      ((isOpen_extChartAt_target a).mem_nhds (hsub hz))).differentiableAt (by simp)
  change ‖fderiv ℝ (fun y ↦ b y • q y) z‖ ^ 2 ≤ _
  rw [fderiv_fun_smul (hbd.differentiable (by simp) z) hq]
  have hAb : ‖fderiv ℝ (b : Model n → ℝ) z‖ ≤ A := (hU (mem_image_of_mem _ hz)).trans (le_max_left _ _)
  have hnorm : ‖b z • fderiv ℝ q z + (fderiv ℝ (b : Model n → ℝ) z).smulRight (q z)‖ ≤
      ‖fderiv ℝ q z‖ + A * ‖q z‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, Real.norm_of_nonneg b.nonneg]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) b.le_one)
      (mul_le_mul_of_nonneg_right hAb (norm_nonneg _))
  calc
    _ ≤ (‖fderiv ℝ q z‖ + A * ‖q z‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm
    _ ≤ 2 * (A ^ 2 * ‖q z‖ ^ 2 + ‖fderiv ℝ q z‖ ^ 2) := by
      nlinarith [sq_nonneg (‖fderiv ℝ q z‖ - A * ‖q z‖)]
    _ ≤ _ := by
      have h := hCd f z hz
      change ‖fderiv ℝ q z‖ ^ 2 ≤ C * _ at h
      change _ ≤ 2 * A ^ 2 * ‖q z‖ ^ 2 + 2 * C * _
      linarith


private abbrev chartCore (a : M) (b : ContDiffBump ((extChartAt 𝓘(ℝ, Model n) a) a)) :=
  Metric.closedBall ((extChartAt 𝓘(ℝ, Model n) a) a) b.rIn

private abbrev chartCoreMeasure (a : M) (b : ContDiffBump ((extChartAt 𝓘(ℝ, Model n) a) a)) :
    Measure (chartCore a b) :=
  Measure.comap Subtype.val volume

private def chartCoreL2 (a : M) (b : ContDiffBump ((extChartAt 𝓘(ℝ, Model n) a) a))
    (hb : chartCore a b ⊆ (extChartAt 𝓘(ℝ, Model n) a).target) (f : SmoothFun n M) :
    Lp ℂ 2 (chartCoreMeasure a b) :=
  let hT : IsCompact (chartCore a b) := isCompact_closedBall _ _
  letI : CompactSpace (chartCore a b) := isCompact_iff_compactSpace.mp hT
  letI := isFiniteMeasure_comap_compact volume hT
  ContinuousMap.toLp 2 (chartCoreMeasure a b) ℂ
    (⟨fun z ↦ f ((extChartAt 𝓘(ℝ, Model n) a).symm z),
      continuousOn_iff_continuous_restrict.mp (((chartFunction_contDiff a f).continuousOn).mono hb)⟩ :
      C(chartCore a b, ℂ))

private theorem chartCore_dist_lintegral (a : M)
    (b : ContDiffBump ((extChartAt 𝓘(ℝ, Model n) a) a))
    (hb : chartCore a b ⊆ (extChartAt 𝓘(ℝ, Model n) a).target) (f h : SmoothFun n M) :
    ENNReal.ofReal (dist (chartCoreL2 a b hb f) (chartCoreL2 a b hb h) ^ 2) =
      ∫⁻ z in chartCore a b, ENNReal.ofReal
        (‖f ((extChartAt 𝓘(ℝ, Model n) a).symm z) -
          h ((extChartAt 𝓘(ℝ, Model n) a).symm z)‖ ^ 2) ∂volume := by
  unfold chartCoreL2
  rw [continuousMap_dist_lintegral]
  exact lintegral_subtype_comap (μ := (volume : Measure (Model n)))
    (show MeasurableSet (chartCore a b) from Metric.isClosed_closedBall.measurableSet)
    (fun z ↦ ENNReal.ofReal (‖f ((extChartAt 𝓘(ℝ, Model n) a).symm z) -
      h ((extChartAt 𝓘(ℝ, Model n) a).symm z)‖ ^ 2))

set_option maxHeartbeats 1800000 in
private theorem chartCore_compact [T2Space M]
    (g : Metric n M) (μ : Measure M) [IsFiniteMeasure μ] (hμ : IsRiemannianVolume g μ) (a : M)
    (b : ContDiffBump ((extChartAt 𝓘(ℝ, Model n) a) a))
    (hb : Metric.closedBall ((extChartAt 𝓘(ℝ, Model n) a) a) b.rOut ⊆
      (extChartAt 𝓘(ℝ, Model n) a).target)
    (hb' : chartCore a b ⊆ (extChartAt 𝓘(ℝ, Model n) a).target)
    {ι : Type*} (f : ι → SmoothFun n M) {B : ℝ} (hB : 0 ≤ B)
    (hL : ∀ i, ‖smoothToL2 μ (f i)‖ ≤ B)
    (hE : ∀ i, (∫ x, (differentialPairing g (f i) (f i) x).re ∂μ) ≤ B) :
    TotallyBounded (range (fun i ↦ chartCoreL2 a b hb' (f i))) := by
  let e := extChartAt 𝓘(ℝ, Model n) a
  let D := Metric.closedBall (e a) b.rOut
  have hD : IsCompact D := isCompact_closedBall _ _
  have hDm := hD.isClosed.measurableSet
  let T := chartCore a b
  have hT : IsCompact T := isCompact_closedBall _ _
  letI : CompactSpace T := isCompact_iff_compactSpace.mp hT
  letI : IsFiniteMeasure (chartCoreMeasure a b) := isFiniteMeasure_comap_compact volume hT
  obtain ⟨c, U, hc, _, hden⟩ := chartDensity_bounds g a hD
    ⟨e a, Metric.mem_closedBall_self b.rOut_pos.le⟩ hb
  have hlo : ∀ z ∈ D, c ≤ chartDensity g a z := fun z hz ↦ (hden z hz).1
  let F := fun i ↦ localizedSmooth a b (f i)
  have hF (i : ι) : ContDiff ℝ 1 (F i) := localizedSmooth_contDiff a b hb (f i)
  have hs (i : ι) : tsupport (F i) ⊆ D := localizedSmooth_support a b (f i)
  have hFC (i : ι) : HasCompactSupport (F i) :=
    hD.of_isClosed_subset isClosed_closure (hs i)
  let Q := fun i (x : M) ↦ ENNReal.ofReal (‖f i x‖ ^ 2)
  let E := fun i (x : M) ↦ ENNReal.ofReal ((differentialPairing g (f i) (f i) x).re)
  have hQc (i : ι) : Continuous (Q i) :=
    ENNReal.continuous_ofReal.comp ((f i).contMDiff.continuous.norm.pow 2)
  have hEc (i : ι) : Continuous (E i) :=
    ENNReal.continuous_ofReal.comp (Complex.continuous_re.comp (pairing_continuous g (f i) (f i)))
  have hQ (i : ι) : (∫⁻ z in D, Q i (e.symm z) ∂volume) ≤ ENNReal.ofReal (B ^ 2 / c) := by
    apply chartLIntegral_le g μ hμ a hD hb hc hlo (Q i) (hQc i)
    let P : C(M, ℂ) := ⟨f i, (f i).contMDiff.continuous⟩
    have hp := continuousMap_dist_lintegral μ P 0
    rw [map_zero, dist_zero_right] at hp
    change ENNReal.ofReal (‖smoothToL2 μ (f i)‖ ^ 2) =
      (∫⁻ x, ENNReal.ofReal (‖f i x - (0 : ℂ)‖ ^ 2) ∂μ) at hp
    simp only [sub_zero] at hp
    rw [← hp]
    exact ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (norm_nonneg _) hB).mpr (hL i))
  have hEn (i : ι) : (∫⁻ z in D, E i (e.symm z) ∂volume) ≤ ENNReal.ofReal (B / c) := by
    apply chartLIntegral_le g μ hμ a hD hb hc hlo (E i) (hEc i)
    have hi : Integrable (fun x ↦ (differentialPairing g (f i) (f i) x).re) μ :=
      (Complex.continuous_re.comp (pairing_continuous g (f i) (f i))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    dsimp [E]
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall (energy_pointwise_nonneg g (f i)))]
    exact ENNReal.ofReal_le_ofReal (hE i)
  have hL1 (i : ι) : (∫ z, ‖F i z‖ ∂volume) ≤ (volume D).toReal + B ^ 2 / c := by
    refine integral_norm_bound_from_local_square hDm hD.measure_lt_top.ne (hF i).continuous
      ((hF i).continuous.integrable_of_hasCompactSupport (hFC i)) (fun z hz ↦ ?_) (by positivity) ?_
    · exact image_eq_zero_of_notMem_tsupport (fun hs' ↦ hz (hs i hs'))
    · refine (lintegral_mono_ae (Filter.Eventually.of_forall fun z ↦ ?_)).trans (hQ i)
      apply ENNReal.ofReal_le_ofReal
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      change ‖b z • f i (e.symm z)‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg b.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) b.le_one
  obtain ⟨A, C, hA, hC, hbder⟩ := localizedSmooth_fderiv_bound g a b hb
  have hDer (i : ι) : (∫⁻ z, ENNReal.ofReal (‖fderiv ℝ (F i) z‖ ^ 2) ∂volume) ≤
      ENNReal.ofReal (A * (B ^ 2 / c) + C * (B / c)) := by
    have hv (z : Model n) (hz : z ∉ D) :
        ENNReal.ofReal (‖fderiv ℝ (F i) z‖ ^ 2) = 0 := by
      rw [fderiv_of_notMem_tsupport ℝ (fun hz' ↦ hz (hs i hz'))]
      simp
    rw [lintegral_restrict_of_vanishes volume hDm hv]
    have hQA : AEMeasurable (fun z ↦ Q i (e.symm z)) (volume.restrict D) :=
      ((hQc i).comp_continuousOn
        ((contMDiffOn_extChartAt_symm (n := ∞) a).continuousOn.mono hb)).aemeasurable hDm
    have hEA : AEMeasurable (fun z ↦ E i (e.symm z)) (volume.restrict D) :=
      ((hEc i).comp_continuousOn
        ((contMDiffOn_extChartAt_symm (n := ∞) a).continuousOn.mono hb)).aemeasurable hDm
    calc
      _ ≤ ∫⁻ z in D, (ENNReal.ofReal A * Q i (e.symm z) + ENNReal.ofReal C * E i (e.symm z)) ∂volume := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hDm] with z hz
        have hpos := energy_pointwise_nonneg g (f i) (e.symm z)
        dsimp only [Q, E]
        rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul hC,
          ← ENNReal.ofReal_add (by positivity) (mul_nonneg hC hpos)]
        exact ENNReal.ofReal_le_ofReal (hbder (f i) z hz)
      _ = ENNReal.ofReal A * (∫⁻ z in D, Q i (e.symm z) ∂volume) +
          ENNReal.ofReal C * (∫⁻ z in D, E i (e.symm z) ∂volume) := by
        have hAQ : AEMeasurable (fun z ↦ ENNReal.ofReal A * Q i (e.symm z))
            (volume.restrict D) := aemeasurable_const.mul hQA
        rw [lintegral_add_left' hAQ, lintegral_const_mul'' _ hQA,
          lintegral_const_mul'' _ hEA]
      _ ≤ _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hA,
          ENNReal.ofReal_mul hC]
        exact add_le_add (mul_le_mul' le_rfl (hQ i)) (mul_le_mul' le_rfl (hEn i))
  have hpre := euclidean_local_compactness volume hT F hF hFC
    (by positivity) (by positivity) hL1 hDer
  have heq (i : ι) : (⟨fun z : T ↦ F i z, (hF i).continuous.comp continuous_subtype_val⟩ : C(T, ℂ)) =
      ⟨fun z ↦ f i (e.symm z),
        continuousOn_iff_continuous_restrict.mp ((chartFunction_contDiff a (f i)).continuousOn.mono hb')⟩ := by
    ext z
    change b (z : Model n) • f i (e.symm z) = _
    rw [b.one_of_mem_closedBall z.property, one_smul]
    rfl
  simpa only [heq, chartCoreL2] using hpre

private theorem chartCore_dist_bound [T2Space M]
    (g : Metric n M) (μ : Measure M) (hμ : IsRiemannianVolume g μ) (a : M)
    (b : ContDiffBump ((extChartAt 𝓘(ℝ, Model n) a) a))
    (hb : chartCore a b ⊆ (extChartAt 𝓘(ℝ, Model n) a).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f h : SmoothFun n M,
      (∫⁻ x in chartPatch a (chartCore a b), ENNReal.ofReal (‖f x - h x‖ ^ 2) ∂μ) ≤
        ENNReal.ofReal (C * dist (chartCoreL2 a b hb f) (chartCoreL2 a b hb h) ^ 2) := by
  let e := extChartAt 𝓘(ℝ, Model n) a
  let T := chartCore a b
  have hT : IsCompact T := isCompact_closedBall _ _
  obtain ⟨_, C, _, hC, hden⟩ := chartDensity_bounds g a hT
    ⟨e a, Metric.mem_closedBall_self b.rIn_pos.le⟩ hb
  refine ⟨C, hC, fun f h ↦ ?_⟩
  let H := fun x : M ↦ ENNReal.ofReal (‖f x - h x‖ ^ 2)
  have hH : Continuous H :=
    ENNReal.continuous_ofReal.comp ((f.contMDiff.continuous.sub h.contMDiff.continuous).norm.pow 2)
  change (∫⁻ x in chartPatch a T, H x ∂μ) ≤ _
  rw [chartPatch_lintegral g μ hμ a hT hb H hH, ENNReal.ofReal_mul hC,
    chartCore_dist_lintegral, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hT.isClosed.measurableSet] with z hz
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hden z hz).2) le_rfl



section Measure

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M] (μ : Measure M)
  [IsFiniteMeasure μ]

private def smoothL2Map : SmoothFun n M →ₗ[ℂ] L2 μ :=
  (ContinuousMap.toLp 2 μ ℂ).toLinearMap.comp
    (show SmoothFun n M →ₗ[ℂ] C(M, ℂ) from
    { toFun := fun (f : SmoothFun n M) ↦ ⟨f, f.contMDiff.continuous⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl })

private def driftL2Map
    (X : ContMDiffSection 𝓘(ℝ, Model n) (Model n) ∞
      (fun x : M ↦ TangentSpace 𝓘(ℝ, Model n) x)) : SmoothFun n M →ₗ[ℂ] L2 μ :=
  (ContinuousMap.toLp 2 μ ℂ).toLinearMap.comp
    (show SmoothFun n M →ₗ[ℂ] C(M, ℂ) from
    { toFun := fun f ↦ ⟨_, drift_continuous X f⟩
      map_add' := fun f h ↦ ContinuousMap.ext fun x ↦ by
        change differential (n := n) (f+h : SmoothFun n M) x (X x) = _
        rw [differential_add]
        rfl
      map_smul' := fun c f ↦ ContinuousMap.ext fun x ↦ by
        change differential (n := n) (c • f : SmoothFun n M) x (X x) = _
        rw [differential_smul]
        rfl })

private def energyCore (g : Metric n M)
    (hp : ∀ f h : SmoothFun n M, Integrable (differentialPairing g f h) μ) :
    PreInnerProductSpace.Core ℂ (SmoothFun n M) where
  inner h f := ∫ x, differentialPairing g f h x ∂μ
  conj_inner_symm f h := by
    rw [← integral_conj]
    exact integral_congr_ae (Filter.Eventually.of_forall (pairing_conj g f h))
  re_inner_nonneg f := by
    change 0 ≤ (∫ x, differentialPairing g f f x ∂μ).re
    change 0 ≤ RCLike.re (∫ x, differentialPairing g f f x ∂μ)
    rw [← integral_re (hp _ _)]
    exact integral_nonneg (energy_pointwise_nonneg g f)
  add_left h k f := by
    simp_rw [pairing_add_right]
    exact integral_add (hp _ _) (hp _ _)
  smul_left h f c := by
    simp_rw [pairing_smul_right]
    exact integral_const_mul _ _

private theorem driftL2_energy_bound (g : Metric n M)
    (X : ContMDiffSection 𝓘(ℝ, Model n) (Model n) ∞
      (fun x : M ↦ TangentSpace 𝓘(ℝ, Model n) x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : SmoothFun n M, ‖driftL2Map μ X f‖ ^ 2 ≤
      C ^ 2 * (∫ x, (differentialPairing g f f x).re ∂μ) := by
  let V := fun x : M ↦ TangentSpace 𝓘(ℝ, Model n) x
  letI : RiemannianBundle V := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (Model n) V :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  have hX : Continuous fun x : M ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, Model n) M) :=
    X.contMDiff.continuous
  have hXX : Continuous (fun x ↦ g.inner x (X x) (X x)) := hX.inner_bundle hX
  obtain ⟨B, hB⟩ := (isCompact_univ.image hXX).bddAbove
  let C := Real.sqrt (max B 0)
  have hC : C ^ 2 = max B 0 := Real.sq_sqrt (le_max_right _ _)
  refine ⟨C, Real.sqrt_nonneg _, fun f ↦ ?_⟩
  let F : C(M, ℂ) := ⟨_, drift_continuous X f⟩
  have hI : Integrable (fun x ↦ F x * star (F x)) μ :=
    (F.continuous.mul F.continuous.star).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hr : ‖driftL2Map μ X f‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 ∂μ := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    change RCLike.re ⟪ContinuousMap.toLp 2 μ ℂ F, ContinuousMap.toLp 2 μ ℂ F⟫_ℂ = _
    rw [ContinuousMap.inner_toLp]
    change RCLike.re (∫ x, F x * star (F x) ∂μ) = _
    rw [← integral_re hI]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    change (F x * star (F x)).re = ‖F x‖ ^ 2
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hr, ← integral_const_mul]
  have h1 := (F.continuous.norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) (μ := μ)
  have h2 := ((Complex.continuous_re.comp (pairing_continuous g f f)).const_mul
    (C ^ 2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) (μ := μ)
  refine integral_mono h1 h2 (fun x ↦ ?_)
  refine (pointwise_drift_bound g x f (X x)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (energy_pointwise_nonneg g f x)
  rw [hC]
  exact (hB (mem_image_of_mem _ (mem_univ x))).trans (le_max_left _ _)


end Measure

private def weakIntegrand (z : ℂ) (f h : SmoothFun n M) (x : M) : ℂ :=
  differentialPairing g f h x +
    (z * f x - differential (n := n) f x (X x)) * star (h x)

private theorem inner_smooth (f h : SmoothFun n M) :
    ⟪smoothToL2 μ h, smoothToL2 μ f⟫_ℂ = ∫ x, f x * star (h x) ∂μ :=
  ContinuousMap.inner_toLp μ ⟨h, h.contMDiff.continuous⟩ ⟨f, f.contMDiff.continuous⟩

private theorem weak_integral_shift (a z : ℂ) (f h : SmoothFun n M)
    (hi : Integrable (weakIntegrand g X a f h) μ) :
    (∫ x, weakIntegrand g X z f h x ∂μ) =
      (∫ x, weakIntegrand g X a f h x ∂μ) +
        (z - a) * ⟪smoothToL2 μ h, smoothToL2 μ f⟫_ℂ := by
  have hc : Continuous (fun x ↦ f x * star (h x)) :=
    f.contMDiff.continuous.mul h.contMDiff.continuous.star
  have hfi := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := μ)
  rw [inner_smooth, ← integral_const_mul,
    ← integral_add hi (hfi.const_mul (z - a))]
  congr 1
  funext x
  unfold weakIntegrand
  ring

private theorem shiftedGraph_change (a z : ℂ) (u w : L2 μ)
    (hi : ∀ f h, Integrable (weakIntegrand g X a f h) μ) :
    shiftedGraph g μ X z u w ↔ shiftedGraph g μ X a u (w - (z-a) • u) := by
  constructor
  · rintro ⟨f, hfu, hc, hw⟩
    refine ⟨f, hfu, hc, fun h ↦ ?_⟩
    have ht : Tendsto (fun k ↦ (z-a) * ⟪smoothToL2 μ h, smoothToL2 μ (f k)⟫_ℂ)
        atTop (𝓝 ((z-a) * ⟪smoothToL2 μ h, u⟫_ℂ)) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.inner hfu)
    specialize hw h
    change Tendsto (fun k ↦ ∫ x, weakIntegrand g X z (f k) h x ∂μ)
      atTop (𝓝 ⟪smoothToL2 μ h, w⟫_ℂ) at hw
    simp only [weak_integral_shift g μ X a z _ _ (hi _ _)] at hw
    have hs := hw.sub ht
    change Tendsto (fun k ↦ ∫ x, weakIntegrand g X a (f k) h x ∂μ)
      atTop (𝓝 ⟪smoothToL2 μ h, w - (z-a) • u⟫_ℂ)
    simpa only [Pi.sub_apply, add_sub_cancel_right, inner_sub_right, inner_smul_right]
      using hs
  · rintro ⟨f, hfu, hc, hw⟩
    refine ⟨f, hfu, hc, fun h ↦ ?_⟩
    have ht : Tendsto (fun k ↦ (z-a) * ⟪smoothToL2 μ h, smoothToL2 μ (f k)⟫_ℂ)
        atTop (𝓝 ((z-a) * ⟪smoothToL2 μ h, u⟫_ℂ)) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.inner hfu)
    specialize hw h
    change Tendsto (fun k ↦ ∫ x, weakIntegrand g X a (f k) h x ∂μ)
      atTop (𝓝 ⟪smoothToL2 μ h, w - (z-a) • u⟫_ℂ) at hw
    change Tendsto (fun k ↦ ∫ x, weakIntegrand g X z (f k) h x ∂μ)
      atTop (𝓝 ⟪smoothToL2 μ h, w⟫_ℂ)
    simp only [weak_integral_shift g μ X a z _ _ (hi _ _)]
    simpa only [Pi.add_apply, inner_sub_right, inner_smul_right, sub_add_cancel]
      using hw.add ht

private theorem shifted_mem_spectrum (a z : ℂ) (R : L2 μ →L[ℂ] L2 μ)
    (hi : ∀ f h, Integrable (weakIntegrand g X a f h) μ)
    (hR : ∀ u w : L2 μ, shiftedGraph g μ X a u w ↔ R w = u)
    (hz : z ∈ driftedLaplacianSpectrum g μ X) :
    z ≠ a ∧ (a-z)⁻¹ ∈ spectrum ℂ R := by
  change ¬ ∃ R' : L2 μ →L[ℂ] L2 μ, ∀ u w, shiftedGraph g μ X z u w ↔ R' w = u at hz
  have hza : z ≠ a := fun he ↦ hz (he ▸ ⟨R, hR⟩)
  refine ⟨hza, ?_⟩
  let c := a-z
  let s : ℂ := c⁻¹
  have hc : c ≠ 0 := sub_ne_zero.mpr hza.symm
  have hsc : s * c = 1 := inv_mul_cancel₀ hc
  change ¬ IsUnit (algebraMap ℂ (L2 μ →L[ℂ] L2 μ) s - R)
  rintro ⟨U, hU⟩
  have hU_apply (x : L2 μ) : (U : L2 μ →L[ℂ] L2 μ) x = s • x - R x := by
    rw [hU]
    simp [Algebra.algebraMap_eq_smul_one]
  let S : L2 μ →L[ℂ] L2 μ := (↑U⁻¹ : L2 μ →L[ℂ] L2 μ).comp (s • R)
  apply hz
  refine ⟨S, fun u w ↦ ?_⟩
  rw [shiftedGraph_change g μ X a z u w hi, hR]
  have hs_equiv : S w = u ↔ (U : L2 μ →L[ℂ] L2 μ) u = s • R w := by
    constructor
    · intro h
      rw [← h]
      change ((U : L2 μ →L[ℂ] L2 μ) * (↑U⁻¹ : L2 μ →L[ℂ] L2 μ)) (s • R w) = _
      simp
    · intro h
      change (↑U⁻¹ : L2 μ →L[ℂ] L2 μ) (s • R w) = u
      rw [← h]
      change ((↑U⁻¹ : L2 μ →L[ℂ] L2 μ) * (U : L2 μ →L[ℂ] L2 μ)) u = _
      simp
  rw [hs_equiv, hU_apply]
  have hza' : z - a = -c := by dsimp [c]; ring
  rw [hza']
  simp only [map_sub, map_add, map_smul, neg_smul, sub_neg_eq_add]
  calc
    R w + c • R u = u ↔ s • (R w + c • R u) = s • u :=
      (smul_right_injective (L2 μ) (inv_ne_zero hc)).eq_iff.symm
    _ ↔ s • u - R u = s • R w := by
      rw [smul_add, smul_smul, hsc, one_smul]
      exact ⟨fun h ↦ eq_sub_of_add_eq h |>.symm,
        fun h ↦ by rw [← h, sub_add_cancel]⟩

private theorem finite_of_compact_resolvent (a : ℂ) (R : L2 μ →L[ℂ] L2 μ)
    (hi : ∀ f h, Integrable (weakIntegrand g X a f h) μ)
    (hRc : IsCompactOperator R)
    (hR : ∀ u w : L2 μ, shiftedGraph g μ X a u w ↔ R w = u)
    (K : Set ℂ) (hK : IsCompact K) :
    (K ∩ driftedLaplacianSpectrum g μ X).Finite := by
  obtain ⟨B, hB⟩ := hK.bddAbove_image (continuous_const.sub continuous_id
    (f := fun _ : ℂ ↦ a)).norm.continuousOn
  let C := max B 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  have hf := finite_large_spectral_values R hRc (inv_pos.mpr hC)
  let F : ℂ → ℂ := fun z ↦ (a-z)⁻¹
  apply Set.Finite.of_finite_image (f := F) ?_ (fun x _ y _ h ↦ ?_)
  · refine hf.subset ?_
    rintro p ⟨z, ⟨hzK, hzspec⟩, rfl⟩
    obtain ⟨hz, hRspec⟩ := shifted_mem_spectrum g μ X a z R hi hR hzspec
    refine ⟨hRspec, ?_⟩
    change C⁻¹ ≤ ‖(a-z)⁻¹‖
    rw [norm_inv]
    exact inv_anti₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm))
      ((hB (Set.mem_image_of_mem _ hzK)).trans (le_max_left _ _))
  · exact sub_right_injective (inv_injective h)


set_option maxHeartbeats 1000000 in
private theorem chartCore_cover :
    ∃ (b : (a : M) → ContDiffBump ((extChartAt 𝓘(ℝ, Model n) a) a))
      (t : Finset M),
      (∀ a : M, Metric.closedBall ((extChartAt 𝓘(ℝ, Model n) a) a) (b a).rOut ⊆
        (extChartAt 𝓘(ℝ, Model n) a).target) ∧
      (⋃ j : ↥(↑t : Set M), chartPatch (j : M) (chartCore (j : M) (b j))) = univ := by
  classical
  let e := fun a : M ↦ extChartAt 𝓘(ℝ, Model n) a
  have hbump (a : M) : ∃ b : ContDiffBump (e a a),
      Metric.closedBall (e a a) b.rOut ⊆ (e a).target := by
    have ha : e a a ∈ (e a).target := (e a).map_source (mem_extChartAt_source a)
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      ((isOpen_extChartAt_target (I := 𝓘(ℝ, Model n)) a).mem_nhds ha)
    exact ⟨⟨r / 2, r, half_pos hr, half_lt_self hr⟩, hsub⟩
  choose b hb using hbump
  let U := fun a : M ↦ chartPatch a (chartCore a (b a))
  have hU (a : M) : U a ∈ 𝓝 a := by
    have ha : a ∈ (e a).source := mem_extChartAt_source a
    have hs := (isOpen_extChartAt_source (I := 𝓘(ℝ, Model n)) a).mem_nhds ha
    have hcont := (contMDiffOn_extChartAt (I := 𝓘(ℝ, Model n)) (n := ∞) (x := a)).continuousOn
    have hcont' : ContinuousOn (e a) (e a).source := by
      simpa only [e, extChartAt_source] using hcont
    exact inter_mem hs ((hcont'.continuousAt hs).preimage_mem_nhds
      (Metric.closedBall_mem_nhds _ (b a).rIn_pos))
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover U hU
  let J := ↥(↑t : Set M)
  have hcover : (⋃ j : J, U j) = univ := by
    apply eq_univ_of_forall
    intro x
    have hx : x ∈ ⋃ a ∈ t, U a := by simpa only [ht, top_eq_univ] using (mem_univ x)
    obtain ⟨a, ha⟩ := mem_iUnion.mp hx
    obtain ⟨hat, hxa⟩ := mem_iUnion.mp ha
    exact mem_iUnion.mpr ⟨⟨a, hat⟩, hxa⟩
  exact ⟨b, t, hb, hcover⟩

set_option maxHeartbeats 1200000 in
private theorem riemannian_rellich [T2Space M] (g : Metric n M) (μ : Measure M)
    [IsFiniteMeasure μ] (hμ : IsRiemannianVolume g μ) :
    ∀ B : ℝ, TotallyBounded (smoothToL2 μ '' {f : SmoothFun n M |
      ‖smoothToL2 μ f‖ ≤ B ∧ (∫ x, (differentialPairing g f f x).re ∂μ) ≤ B}) := by
  classical
  intro B
  obtain ⟨b, t, hb, ht⟩ := chartCore_cover (n := n) (M := M)
  let U := fun a : M ↦ chartPatch a (chartCore a (b a))
  let J := ↥(↑t : Set M)
  letI : Fintype J := FinsetCoe.fintype t
  have hcover : (⋃ j : J, U j) = univ := ht
  have hb' (a : M) : chartCore a (b a) ⊆ (extChartAt 𝓘(ℝ, Model n) a).target :=
    (Metric.closedBall_subset_closedBall (b a).rIn_lt_rOut.le).trans (hb a)
  let ι := {f : SmoothFun n M // ‖smoothToL2 μ f‖ ≤ B ∧
    (∫ x, (differentialPairing g f f x).re ∂μ) ≤ B}
  let p : ι → L2 μ := fun i ↦ smoothToL2 μ i.val
  let q : ι → (j : J) → Lp ℂ 2 (chartCoreMeasure (j : M) (b j)) :=
    fun i j ↦ chartCoreL2 (j : M) (b j) (hb' j) i.val
  have hq (j : J) : TotallyBounded (range (fun i ↦ q i j)) :=
    chartCore_compact g μ hμ (j : M) (b j) (hb j) (hb' j) (fun i : ι ↦ i.val) (le_max_right B 0)
      (fun i ↦ i.property.1.trans (le_max_left B 0)) (fun i ↦ i.property.2.trans (le_max_left B 0))
  have hbounds (j : J) : ∃ D : ℝ, 0 ≤ D ∧ ∀ i k : ι,
      (∫⁻ x in U j, ENNReal.ofReal (‖i.val x - k.val x‖ ^ 2) ∂μ) ≤
        ENNReal.ofReal (D * dist (q i j) (q k j) ^ 2) := by
    obtain ⟨D, hD, hD'⟩ := chartCore_dist_bound g μ hμ (j : M) (b j) (hb' j)
    exact ⟨D, hD, fun i k ↦ hD' i.val k.val⟩
  choose C hC hbound using hbounds
  have hd (i k : ι) : dist (p i) (p k) ^ 2 ≤ ∑ j, C j * dist (q i j) (q k j) ^ 2 := by
    let H := fun x : M ↦ ENNReal.ofReal (‖i.val x - k.val x‖ ^ 2)
    have hdist : ENNReal.ofReal (dist (p i) (p k) ^ 2) = ∫⁻ x, H x ∂μ :=
      continuousMap_dist_lintegral μ ⟨i.val, i.val.contMDiff.continuous⟩
        ⟨k.val, k.val.contMDiff.continuous⟩
    exact squared_distance_of_finite_cover μ (fun j : J ↦ U j) hcover H (dist (p i) (p k))
      (fun j ↦ C j * dist (q i j) (q k j) ^ 2)
      (fun j ↦ mul_nonneg (hC j) (sq_nonneg _)) hdist (fun j ↦ hbound j i k)
  refine (totallyBounded_of_finite_distance_control p q C hC hq hd).subset ?_
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨⟨f, hf⟩, rfl⟩

private theorem compact_shifted_inverse [T2Space M] (g : Metric n M) (μ : Measure M) [IsFiniteMeasure μ]
    (X : ContMDiffSection 𝓘(ℝ, Model n) (Model n) ∞
      (fun x : M ↦ TangentSpace 𝓘(ℝ, Model n) x))
    (hμ : IsRiemannianVolume g μ) :
    ∃ (a : ℂ) (R : L2 μ →L[ℂ] L2 μ),
      (∀ f h, Integrable (weakIntegrand g X a f h) μ) ∧
      IsCompactOperator R ∧ ∀ u w, shiftedGraph g μ X a u w ↔ R w = u := by
  have hp (f h : SmoothFun n M) : Integrable (differentialPairing g f h) μ :=
    (pairing_continuous g f h).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨C, hC, hdr⟩ := driftL2_energy_bound μ g X
  have hrel := riemannian_rellich g μ hμ
  let b := energyCore μ g hp
  let j := smoothL2Map (n := n) μ
  let d := driftL2Map μ X
  have he (f : SmoothFun n M) :
      (b.inner f f).re = ∫ x, (differentialPairing g f f x).re ∂μ := by
    change RCLike.re (∫ x, differentialPairing g f f x ∂μ) = _
    exact (integral_re (hp f f)).symm
  have hj (f : SmoothFun n M) : j f = smoothToL2 μ f := rfl
  have hjf : (j : SmoothFun n M → L2 μ) = smoothToL2 μ := funext hj
  obtain ⟨R, hRc, hR⟩ := weak_inverse_of_energy b j d hC
    (fun f ↦ by rw [he]; exact hdr f) (fun B ↦ by simpa only [he, hjf, hj] using hrel B)
  let a : ℂ := (((C+1)^2 : ℝ) : ℂ)
  have hfs (f h : SmoothFun n M) : Integrable (fun x ↦ f x * star (h x)) μ := by
    exact (f.contMDiff.continuous.mul h.contMDiff.continuous.star).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hds (f h : SmoothFun n M) :
      Integrable (fun x ↦ differential (n := n) f x (X x) * star (h x)) μ := by
    exact ((drift_continuous X f).mul h.contMDiff.continuous.star).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpoint (f h : SmoothFun n M) : weakIntegrand g X a f h =
      (differentialPairing g f h + fun x ↦ a * (f x * star (h x))) -
        fun x ↦ differential (n := n) f x (X x) * star (h x) := by
    funext x
    simp only [weakIntegrand, Pi.sub_apply, Pi.add_apply]
    ring
  have hweak (f h : SmoothFun n M) :
      (∫ x, weakIntegrand g X a f h x ∂μ) =
        b.inner h f + a * ⟪j h, j f⟫_ℂ - ⟪j h, d f⟫_ℂ := by
    rw [hpoint]
    change (∫ x, (differentialPairing g f h x + a * (f x * star (h x))) -
      differential (n := n) f x (X x) * star (h x) ∂μ) = _
    have ha : Integrable (fun x ↦ a * (f x * star (h x))) μ := (hfs f h).const_mul a
    have hab : Integrable (fun x ↦ differentialPairing g f h x + a * (f x * star (h x))) μ := (hp f h).add ha
    rw [integral_sub hab (hds f h), integral_add (hp f h) ha, integral_const_mul]
    have hi : ⟪j h, d f⟫_ℂ =
        ∫ x, differential (n := n) f x (X x) * star (h x) ∂μ :=
      ContinuousMap.inner_toLp μ ⟨h, h.contMDiff.continuous⟩ ⟨_, drift_continuous X f⟩
    rw [hi]
    change _ = (∫ x, differentialPairing g f h x ∂μ) +
      a * ⟪smoothToL2 μ h, smoothToL2 μ f⟫_ℂ - _
    rw [inner_smooth]
  refine ⟨a, R, ?_, hRc, fun u w ↦ ?_⟩
  · intro f h
    rw [hpoint]
    exact ((hp f h).add ((hfs f h).const_mul a)).sub (hds f h)
  · change (∃ f : ℕ → SmoothFun n M,
        Tendsto (fun k ↦ j (f k)) atTop (𝓝 u) ∧
        (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N, ∀ l ≥ N,
          (∫ x, (differentialPairing g (f k - f l : SmoothFun n M)
            (f k - f l : SmoothFun n M) x).re ∂μ) < ε) ∧
        ∀ h : SmoothFun n M, Tendsto (fun k ↦ ∫ x, weakIntegrand g X a (f k) h x ∂μ)
          atTop (𝓝 ⟪j h, w⟫_ℂ)) ↔ R w = u
    simpa only [he, hweak] using hR u w

end

end OMA.MO311106

theorem OMA.solution : type_of% @OMA.S_mo_311106.main := by
  intro n M _ _ _ _ _ _ _ _ g μ _ X hμ K hK
  obtain ⟨a, R, hi, hc, hR⟩ := OMA.MO311106.compact_shifted_inverse g μ X hμ
  exact OMA.MO311106.finite_of_compact_resolvent g μ X a R hi hc hR K hK
