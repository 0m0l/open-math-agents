import OMAStatements.S_mo_65944

open OMA.S_mo_65944
open Set Filter MeasureTheory Complex ContinuousLinearMap Function Metric
open scoped Topology Convolution

namespace OMA.P_mo_65944

lemma smooth_case (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ) (hc : γ 0 = γ 1)
    (hm : contourTest γ (fun t => ((γ t).im : ℂ)) ≠ 0)
    (f : ℂ → ℂ) (hf : ContDiff ℝ 1 f)
    (ht : ∀ (z : ℂ) (r : ℝ), 0 < r →
      contourTest γ (fun t => f (z + r • γ t)) = 0) :
    Differentiable ℂ f := by
  intro z
  let L := fderiv ℝ f z
  have hd := hγ.continuous_deriv_one
  have h1 : (∫ t in (0:ℝ)..1, deriv γ t) = 0 := by
    rw [intervalIntegral.integral_deriv_eq_sub (fun t _ => hγ.differentiable one_ne_zero t)
      (hd.intervalIntegrable _ _), hc, sub_self]
  have h2 : (∫ t in (0:ℝ)..1, γ t * deriv γ t) = 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => γ t * γ t / 2) (f' := fun t => γ t * deriv γ t)
      (a := (0:ℝ)) (b := 1)
      (fun t _ => by
        have h := ((hγ.differentiable one_ne_zero t).hasDerivAt.mul
          (hγ.differentiable one_ne_zero t).hasDerivAt).div_const 2
        convert h using 1 <;> first | rfl | ring)
      ((hγ.continuous.mul hd).intervalIntegrable _ _)
    rwa [hc, sub_self] at h
  let F (r t : ℝ) := f (z + r • γ t) * deriv γ t
  let D (r t : ℝ) := fderiv ℝ f (z + r • γ t) (γ t) * deriv γ t
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  have hF (r : ℝ) : Continuous (F r) := by
    dsimp [F]
    fun_prop
  have hD : Continuous (Function.uncurry D) := by
    dsimp [Function.uncurry, D]
    have := hf.continuous_fderiv one_ne_zero
    fun_prop
  have hD' : ∀ r t, HasDerivAt (fun r => F r t) (D r t) r := by
    intro r t
    have h := (hf.differentiable one_ne_zero (z + r • γ t)).hasFDerivAt.comp_hasDerivAt r
      (((hasDerivAt_id r).smul_const (γ t)).const_add z)
    simpa [F, D] using h.mul_const (deriv γ t)
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (-1:ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))).bddAbove_image hD.norm.continuousOn
  have hInt : HasDerivAt (fun r => ∫ t, F r t ∂μ) (∫ t, D 0 t ∂μ) 0 := by
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := F) (F' := D) (bound := fun _ => C)
      (s := Ioo (-1:ℝ) 1) (x₀ := 0)
      (Ioo_mem_nhds (by norm_num) (by norm_num))
      (Eventually.of_forall fun r => (hF r).aestronglyMeasurable)
      ((hF 0).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ?_ (integrable_const C) (Eventually.of_forall fun t r _ => hD' r t)).2
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht r hr
    exact hC ⟨(r,t), ⟨⟨hr.1.le, hr.2.le⟩, ⟨ht.1.le,ht.2⟩⟩, rfl⟩
  have hzero (r : ℝ) (hr : 0 ≤ r) : (∫ t, F r t ∂μ) = 0 := by
    rcases hr.eq_or_lt with rfl | hr
    · simp only [F, zero_smul, add_zero, integral_const_mul]
      rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1), h1, mul_zero]
    · simpa [contourTest, F, μ, intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
        using ht z r hr
  have hz := (hasDerivAt_const (0:ℝ) (0:ℂ)).hasDerivWithinAt (s := Ici (0:ℝ))
  have hz' := hz.congr (fun r hr => hzero r hr) (hzero 0 le_rfl)
  have h3 := (hInt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (hz'.derivWithin (uniqueDiffWithinAt_Ici 0))
  have h4 : (∫ t in (0:ℝ)..1, L (γ t) * deriv γ t) = 0 := by
    simpa [μ, D, L, intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)] using h3
  let c := L Complex.I - Complex.I * L 1
  have hsplit (w : ℂ) : L w = L 1 * w + c * (w.im : ℂ) := by
    have hw : w = w.re • (1:ℂ) + w.im • Complex.I := by
      simpa [Complex.real_smul] using (Complex.re_add_im w).symm
    calc
      L w = L (w.re • (1:ℂ) + w.im • Complex.I) := congrArg L hw
      _ = (w.re : ℂ) * L 1 + (w.im : ℂ) * L Complex.I := by
        rw [map_add, map_smul, map_smul]
        simp only [Complex.real_smul]
      _ = L 1 * ((w.re : ℂ) + w.im * Complex.I) + c * (w.im : ℂ) := by
        dsimp [c]
        ring
      _ = _ := by rw [Complex.re_add_im]
  have h5 : c * contourTest γ (fun t => ((γ t).im : ℂ)) = 0 := by
    calc
      _ = (∫ t in (0:ℝ)..1, L 1 * (γ t * deriv γ t)) +
          (∫ t in (0:ℝ)..1, c * ((γ t).im * deriv γ t)) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h2, mul_zero, zero_add]
        rfl
      _ = (∫ t in (0:ℝ)..1, L (γ t) * deriv γ t) := by
        rw [← intervalIntegral.integral_add
          ((show Continuous (fun t : ℝ => L 1 * (γ t * deriv γ t)) from by fun_prop).intervalIntegrable _ _)
          ((show Continuous (fun t : ℝ => c * ((γ t).im * deriv γ t)) from by fun_prop).intervalIntegrable _ _)]
        apply intervalIntegral.integral_congr
        intro t _
        change L 1 * (γ t * deriv γ t) + c * ((γ t).im * deriv γ t) = L (γ t) * deriv γ t
        rw [hsplit (γ t)]
        ring
      _ = 0 := h4
  have hz := (mul_eq_zero.mp h5).resolve_right hm
  apply (differentiableAt_complex_iff_differentiableAt_real).2
  exact ⟨hf.differentiable one_ne_zero z, by simpa [c, L, sub_eq_zero, smul_eq_mul] using hz⟩

lemma convolution_test (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ)
    (f : ℂ → ℂ) (hf : Continuous f)
    (ht : ∀ (z : ℂ) (r : ℝ), 0 < r →
      contourTest γ (fun t => f (z + r • γ t)) = 0)
    (φ : ℂ → ℝ) (hp : Continuous φ) (hk : HasCompactSupport φ)
    (z : ℂ) (r : ℝ) (hr : 0 < r) :
    contourTest γ (fun t => (φ ⋆[lsmul ℝ ℝ, volume] f) (z + r • γ t)) = 0 := by
  let K := tsupport φ
  let B (t : ℝ) (w : ℂ) := φ w • (f (z + r • γ t - w) * deriv γ t)
  have hd := hγ.continuous_deriv_one
  have hcB : Continuous (Function.uncurry B) := by
    dsimp [B, Function.uncurry]
    fun_prop
  have hB (t : ℝ) (w : ℂ) (hw : w ∉ K) : B t w = 0 := by
    have he : φ w = 0 := notMem_support.mp (fun h => hw (subset_tsupport _ h))
    simp [B, he]
  have hi : Integrable (Function.uncurry B)
      ((volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict K)) := by
    rw [Measure.prod_restrict]
    exact (hcB.continuousOn.integrableOn_compact (isCompact_Icc.prod hk)).mono_set
      (prod_mono Ioc_subset_Icc_self Subset.rfl)
  unfold contourTest
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  calc
    _ = ∫ t in Ioc (0:ℝ) 1, ∫ w in K, B t w := by
      congr 1 with t
      change (φ ⋆[lsmul ℝ ℝ, volume] f) (z + r • γ t) * deriv γ t = _
      rw [convolution_def, ← integral_mul_const]
      simp only [lsmul_apply]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (hB t)]
      congr 1 with w
      simp [B, mul_assoc]
    _ = ∫ w in K, ∫ t in Ioc (0:ℝ) 1, B t w := integral_integral_swap hi
    _ = 0 := by
      have h (w : ℂ) : (∫ t in Ioc (0:ℝ) 1, B t w) = 0 := by
        simp only [B, integral_smul]
        have h := ht (z - w) r hr
        unfold contourTest at h
        rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)] at h
        simp only [show ∀ t : ℝ, z + r • γ t - w = z - w + r • γ t from fun t => by abel, h, smul_zero]
      simp [h]

end OMA.P_mo_65944

open OMA.P_mo_65944

theorem OMA.solution : type_of% @OMA.S_mo_65944.main := by
  intro γ hγ hc hm f hf ht
  let φ (n : ℕ) : ContDiffBump (0:ℂ) :=
    ⟨1 / (2 * (n+1 : ℝ)), 1 / (n+1 : ℝ), by positivity, by
      apply one_div_lt_one_div_of_lt (by positivity)
      linarith⟩
  let F (n : ℕ) : ℂ → ℂ := (φ n).normed volume ⋆[lsmul ℝ ℝ, volume] f
  have hF (n : ℕ) : Differentiable ℂ (F n) := by
    apply smooth_case γ hγ hc hm
    · exact (φ n).hasCompactSupport_normed.contDiff_convolution_left _
        (φ n).contDiff_normed hf.locallyIntegrable
    · exact convolution_test γ hγ f hf ht _ (φ n).continuous_normed (φ n).hasCompactSupport_normed
  have hb : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hu : TendstoLocallyUniformlyOn F f atTop univ := by
    rw [isOpen_univ.tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro x _
    let l := (atTop : Filter ℕ) ×ˢ 𝓝 x
    have h₁ : Tendsto (fun y : ℕ × ℂ => f y.2) l (𝓝 (f x)) :=
      (hf.tendsto x).comp tendsto_snd
    have h₂ : Tendsto (fun y : ℕ × ℂ => F y.1 y.2) l (𝓝 (f x)) := by
      apply ContDiffBump.convolution_tendsto_right (φ := fun y : ℕ × ℂ => φ y.1)
        (g := fun _ => f) (μ := volume) (hb.comp tendsto_fst)
        (Eventually.of_forall fun _ => hf.aestronglyMeasurable)
      · exact (hf.tendsto x).comp tendsto_snd
      · exact tendsto_snd
    exact (h₁.prodMk_nhds h₂).mono_right (nhds_le_uniformity _)
  exact differentiableOn_univ.mp (hu.differentiableOn
    (Eventually.of_forall fun n => (hF n).differentiableOn) isOpen_univ)
