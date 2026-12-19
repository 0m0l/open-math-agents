import OMAStatements.S_mo_462741

namespace Mo462741Proof

open MeasureTheory Filter Set Complex ContinuousLinearMap
open scoped ENNReal NNReal Topology FourierTransform SchwartzMap RealInnerProductSpace Convolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem fourier_pair {μ ν : Measure E} [SigmaFinite μ] [SigmaFinite ν]
    {f g : E → ℂ} (hf : Integrable f μ) (hg : Integrable g ν) :
    (∫ y, VectorFourier.fourierIntegral Real.fourierChar μ (innerₗ E) f y * g y ∂ν) =
    ∫ x, f x * VectorFourier.fourierIntegral Real.fourierChar ν (innerₗ E) g x ∂μ := by
  have hs : (innerₗ E).flip = innerₗ E := by
    ext x y
    exact real_inner_comm _ _
  simpa only [ContinuousLinearMap.mul_apply', hs]
    using VectorFourier.integral_bilin_fourierIntegral_eq_flip (mul ℂ ℂ)
      (L := innerₗ E) Real.continuous_fourierChar continuous_inner hf hg

private noncomputable def gaussianFactor (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : ℝ :=
  (Real.pi / (↑k + 1)) ^ (Module.finrank ℝ E / 2 : ℝ)

private noncomputable def approximateIdentity (k : ℕ) (x : E) : ℂ :=
  ↑((gaussianFactor E k)⁻¹ * Real.exp (-(↑k + 1) * ‖x‖ ^ 2))

omit [MeasurableSpace E] [BorelSpace E] in
private theorem gaussianFactor_pos (k : ℕ) : 0 < gaussianFactor E k := by
  unfold gaussianFactor
  positivity

private theorem approximateIdentity_integrable (k : ℕ) :
    Integrable (approximateIdentity (E := E) k) := by
  have hb : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (show 0 < ((↑k + 1 : ℝ) : ℂ).re from hb) 0 (0 : E)
  refine (h.const_mul ((gaussianFactor E k)⁻¹ : ℝ)).congr ?_
  filter_upwards with x
  rw [approximateIdentity, Complex.ofReal_mul, Complex.ofReal_exp]
  simp only [zero_mul, add_zero]
  push_cast
  rfl

private theorem approximateIdentity_norm (k : ℕ) :
    (∫ x : E, ‖approximateIdentity k x‖) = 1 := by
  calc
    (∫ x : E, ‖approximateIdentity k x‖) =
        ∫ x : E, (gaussianFactor E k)⁻¹ * Real.exp (-(↑k + 1) * ‖x‖ ^ 2) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [approximateIdentity, Complex.norm_real, Real.norm_of_nonneg]
      exact mul_nonneg (inv_nonneg.mpr (gaussianFactor_pos (E := E) k).le) (Real.exp_nonneg _)
    _ = 1 := by
      rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity)]
      exact inv_mul_cancel₀ (gaussianFactor_pos (E := E) k).ne'

private theorem approximateIdentity_fourier (k : ℕ) (y : E) :
    𝓕 (approximateIdentity (E := E) k) y =
      (Real.exp (-(Real.pi ^ 2 * ‖y‖ ^ 2) / (↑k + 1)) : ℂ) := by
  have hb : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h := fourier_gaussian_innerProductSpace
    (show 0 < ((↑k + 1 : ℝ) : ℂ).re from hb) y
  have hfac : ((Real.pi : ℂ) / ((↑k + 1 : ℝ) : ℂ)) ^
      (Module.finrank ℝ E / 2 : ℂ) = (gaussianFactor E k : ℂ) := by
    rw [gaussianFactor, Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  have hraw : (fun x : E => Complex.exp (-((↑k + 1 : ℝ) : ℂ) * (‖x‖ : ℂ)^2)) =
      fun x => (Real.exp (-(↑k + 1) * ‖x‖ ^ 2) : ℂ) := by
    funext x
    rw [Complex.ofReal_exp]
    push_cast
    rfl
  rw [hfac] at h
  have hsmul : approximateIdentity (E := E) k = ((gaussianFactor E k : ℂ)⁻¹) •
      (fun x : E => Complex.exp (-((↑k + 1 : ℝ) : ℂ) * (‖x‖ : ℂ)^2)) := by
    rw [hraw]
    funext x
    simp [approximateIdentity, smul_eq_mul]
  rw [hsmul]
  have hscale (a : ℂ) (f : E → ℂ) :
      𝓕 (a • f) y = a * 𝓕 f y :=
    congrFun (VectorFourier.fourierIntegral_const_smul Real.fourierChar volume (innerₗ E) f a) y
  rw [hscale, h]
  have hne : (gaussianFactor E k : ℂ) ≠ 0 := by exact_mod_cast
    (gaussianFactor_pos (E := E) k).ne'
  rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

private theorem approximateIdentity_fourier_tendsto (y : E) :
    Tendsto (fun k => 𝓕 (approximateIdentity (E := E) k) y) atTop (𝓝 1) := by
  have hnat : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h := tendsto_const_nhds.div_atTop (a := -(Real.pi ^ 2 * ‖y‖ ^ 2)) hnat
  simp only [approximateIdentity_fourier]
  have hexp : Continuous (fun t : ℝ => (Real.exp t : ℂ)) :=
    Complex.continuous_ofReal.comp Real.continuous_exp
  simpa only [Function.comp_def, Real.exp_zero, Complex.ofReal_one] using (hexp.tendsto 0).comp h

open OMA.S_mo_462741

/-- The complex integral given by the differences of the positive real and imaginary parts. -/
private noncomputable def measureIntegral (p q r s : FiniteMeasure E) (f : E → ℂ) : ℂ :=
  ((∫ x, f x ∂(p : Measure E)) - ∫ x, f x ∂(q : Measure E)) +
    Complex.I * ((∫ x, f x ∂(r : Measure E)) - ∫ x, f x ∂(s : Measure E))

private def HasMeasureParts (m : E → ℂ) : Prop :=
  ∃ p q r s : FiniteMeasure E, ∀ φ : 𝓢(E, ℂ),
    (∫ ξ, m ξ * (𝓕 φ) ξ) = measureIntegral p q r s φ


-- Pass to a weak limit on the one-point compactification. Schwartz tests vanish at infinity.
private theorem positive_density_limit (u : Ultrafilter ℕ) (a : ℕ → E → ℝ)
    (ha : ∀ k, Integrable (a k)) (hn : ∀ k x, 0 ≤ a k x) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ k, (∫ x, a k x) ≤ C) :
    ∃ p : FiniteMeasure E, ∀ φ : 𝓢(E, ℂ),
      Tendsto (fun k => ∫ x, a k x • φ x) (u : Filter ℕ)
        (𝓝 (∫ x, φ x ∂(p : Measure E))) := by
  let : MeasurableSpace (OnePoint E) := borel _
  let : BorelSpace (OnePoint E) := ⟨rfl⟩
  let j : E → OnePoint E := OnePoint.some
  have hj : MeasurableEmbedding j := OnePoint.isOpenEmbedding_coe.measurableEmbedding
  let D (k : ℕ) : FiniteMeasure E :=
    ⟨volume.withDensity (fun x => ENNReal.ofReal (a k x)), ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal (ha k) (ae_of_all _ (hn k))]
      exact ENNReal.ofReal_lt_top⟩⟩
  let M (k : ℕ) := (D k).map j
  have hm (k) : (M k).mass ≤ (⟨C, hC⟩ : ℝ≥0) := by
    refine (FiniteMeasure.mass_map_le _ _).trans ?_
    change (volume.withDensity (fun x => ENNReal.ofReal (a k x)) Set.univ).toNNReal ≤ _
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (ha k) (ae_of_all _ (hn k))]
    exact_mod_cast (show (ENNReal.ofReal (∫ x, a k x)).toReal ≤ C by
      simpa only [ENNReal.toReal_ofReal (integral_nonneg (hn k))] using hb k)
  obtain ⟨ν, -, hν⟩ :=
    IsCompact.ultrafilter_le_nhds'
      (isCompact_setOfPred_finiteMeasure_le_of_compactSpace (OnePoint E) ⟨C, hC⟩)
      (u.map M) (by
        rw [Ultrafilter.mem_map]
        exact Eventually.of_forall hm)
  have hν' : Tendsto M (u : Filter ℕ) (𝓝 ν) := hν
  let p := ν.comap j
  refine ⟨p, fun φ => ?_⟩
  let F : C(OnePoint E, ℂ) :=
    OnePoint.continuousMapMk φ.toContinuousMap 0
      (by rw [coclosedCompact_eq_cocompact]; exact φ.tendsto_cocompact)
  let F' : BoundedContinuousFunction (OnePoint E) ℂ := BoundedContinuousFunction.mkOfCompact F
  have htt := (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hν' F'
  have hleft (k : ℕ) : (∫ t, F' t ∂(M k : Measure (OnePoint E))) =
      ∫ x, a k x • φ x := by
    rw [FiniteMeasure.toMeasure_map, hj.integral_map]
    change (∫ x, φ x ∂(D k : Measure E)) = _
    change (∫ x, φ x ∂(volume.withDensity (fun x => ENNReal.ofReal (a k x)))) = _
    rw [integral_withDensity_eq_integral_toReal_smul₀
      (ha k).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    exact integral_congr_ae (ae_of_all _ (fun x => by simp only [ENNReal.toReal_ofReal (hn k x)]))
  have hright : (∫ t, F' t ∂(ν : Measure (OnePoint E))) =
      ∫ x, φ x ∂(p : Measure E) := by
    change _ = ∫ x, F' (j x) ∂((ν : Measure (OnePoint E)).comap j)
    rw [← hj.integral_map, hj.map_comap]
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun t ht => by rw [OnePoint.notMem_range_coe_iff.mp ht]; rfl)
  simpa only [hleft, hright] using htt

private theorem positiveParts (x : ℝ) : max x 0 - max (-x) 0 = x := by
  by_cases h : 0 ≤ x
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right (le_of_not_ge h), max_eq_left (by linarith), zero_sub, neg_neg]

private theorem complex_density_limit (u : Ultrafilter ℕ) (g : ℕ → E → ℂ)
    (hg : ∀ k, Integrable (g k)) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ k, (∫ x, ‖g k x‖) ≤ C) :
    ∃ p q r s : FiniteMeasure E, ∀ φ : 𝓢(E, ℂ),
      Tendsto (fun k => ∫ x, g k x * φ x) (u : Filter ℕ)
        (𝓝 (measureIntegral p q r s φ)) := by
  let a (k : ℕ) (x : E) := max (g k x).re 0
  let b (k : ℕ) (x : E) := max (-(g k x).re) 0
  let c (k : ℕ) (x : E) := max (g k x).im 0
  let d (k : ℕ) (x : E) := max (-(g k x).im) 0
  have an k x : 0 ≤ a k x := le_max_right _ _
  have bn k x : 0 ≤ b k x := le_max_right _ _
  have cn k x : 0 ≤ c k x := le_max_right _ _
  have dn k x : 0 ≤ d k x := le_max_right _ _
  have ab k x : a k x ≤ ‖g k x‖ :=
    max_le ((le_abs_self _).trans (Complex.abs_re_le_norm _)) (norm_nonneg _)
  have bb k x : b k x ≤ ‖g k x‖ :=
    max_le ((neg_le_abs _).trans (Complex.abs_re_le_norm _)) (norm_nonneg _)
  have cb k x : c k x ≤ ‖g k x‖ :=
    max_le ((le_abs_self _).trans (Complex.abs_im_le_norm _)) (norm_nonneg _)
  have db k x : d k x ≤ ‖g k x‖ :=
    max_le ((neg_le_abs _).trans (Complex.abs_im_le_norm _)) (norm_nonneg _)
  have ha k : Integrable (a k) := (hg k).norm.mono'
    ((continuous_id.max continuous_const).comp_aestronglyMeasurable
      ((hg k).aestronglyMeasurable.re))
    (ae_of_all _ (fun x => by simpa only [Real.norm_of_nonneg (an k x)] using ab k x))
  have hb k : Integrable (b k) := (hg k).norm.mono'
    ((continuous_id.max continuous_const).comp_aestronglyMeasurable
      ((hg k).aestronglyMeasurable.re.neg))
    (ae_of_all _ (fun x => by simpa only [Real.norm_of_nonneg (bn k x)] using bb k x))
  have hc k : Integrable (c k) := (hg k).norm.mono'
    ((continuous_id.max continuous_const).comp_aestronglyMeasurable
      ((hg k).aestronglyMeasurable.im))
    (ae_of_all _ (fun x => by simpa only [Real.norm_of_nonneg (cn k x)] using cb k x))
  have hd k : Integrable (d k) := (hg k).norm.mono'
    ((continuous_id.max continuous_const).comp_aestronglyMeasurable
      ((hg k).aestronglyMeasurable.im.neg))
    (ae_of_all _ (fun x => by simpa only [Real.norm_of_nonneg (dn k x)] using db k x))
  obtain ⟨p, hp⟩ := positive_density_limit u a ha an hC
    (fun k => (integral_mono (ha k) (hg k).norm (ab k)).trans (hbound k))
  obtain ⟨q, hq⟩ := positive_density_limit u b hb bn hC
    (fun k => (integral_mono (hb k) (hg k).norm (bb k)).trans (hbound k))
  obtain ⟨r, hr⟩ := positive_density_limit u c hc cn hC
    (fun k => (integral_mono (hc k) (hg k).norm (cb k)).trans (hbound k))
  obtain ⟨s, hs⟩ := positive_density_limit u d hd dn hC
    (fun k => (integral_mono (hd k) (hg k).norm (db k)).trans (hbound k))
  refine ⟨p, q, r, s, fun φ => ?_⟩
  refine ((hp φ).sub (hq φ) |>.add (((hr φ).sub (hs φ)).const_mul Complex.I)).congr ?_
  intro k
  have hib {v : E → ℝ} (hv : Integrable v) : Integrable (fun x => v x • φ x) :=
    hv.smul_bdd (SchwartzMap.seminorm ℝ 0 0 φ) φ.continuous.aestronglyMeasurable
      (ae_of_all _ (SchwartzMap.norm_le_seminorm ℝ φ))
  have h₁ : Integrable (fun x => a k x • φ x - b k x • φ x) := (hib (ha k)).sub (hib (hb k))
  have h₂ : Integrable (fun x => c k x • φ x - d k x • φ x) := (hib (hc k)).sub (hib (hd k))
  have h₃ : Integrable (fun x => Complex.I * (c k x • φ x - d k x • φ x)) :=
    h₂.const_mul Complex.I
  rw [← integral_sub (hib (ha k)) (hib (hb k)), ← integral_sub (hib (hc k)) (hib (hd k)),
    ← integral_const_mul, ← integral_add h₁ h₃]
  apply integral_congr_ae
  filter_upwards with x
  change a k x • φ x - b k x • φ x + Complex.I * (c k x • φ x - d k x • φ x) = _
  rw [← sub_smul, ← sub_smul]
  change (max (g k x).re 0 - max (-(g k x).re) 0) • φ x +
    Complex.I * ((max (g k x).im 0 - max (-(g k x).im) 0) • φ x) = _
  rw [positiveParts, positiveParts]
  simp only [Complex.real_smul]
  rw [← mul_assoc, ← add_mul]
  congr 1
  rw [mul_comm Complex.I]
  exact Complex.re_add_im _

-- The reflection accounts for taking the forward Fourier transform of the symbol.
set_option maxHeartbeats 1000000 in
private theorem bounded_implies_measure {m : E → ℂ} (hm : MemLp m ∞ volume)
    (h : BoundedOnL1 m) : HasMeasureParts m := by
  obtain ⟨C, hC, h⟩ := h
  choose g hg hC' hfg using
    (fun k => h (approximateIdentity k) (approximateIdentity_integrable k))
  let u := Ultrafilter.of (atTop : Filter ℕ)
  let g' (k : ℕ) (x : E) := g k (-x)
  have hg' (k) : Integrable (g' k) := (hg k).comp_neg
  have hC'' (k) : (∫ x, ‖g' k x‖) ≤ C := by
    change (∫ x, ‖g k (-x)‖) ≤ C
    rw [integral_neg_eq_self (fun x => ‖g k x‖)]
    simpa only [approximateIdentity_norm, mul_one] using hC' k
  obtain ⟨p, q, r, s, hlim⟩ := complex_density_limit u g' hg' hC hC''
  refine ⟨p, q, r, s, fun φ => ?_⟩
  have hf : Integrable (fun ξ => m ξ * (𝓕 φ) ξ) := (𝓕 φ).integrable.mul_of_top_right hm
  have hdom :
      Tendsto (fun k : ℕ => ∫ ξ : E, (𝓕 (approximateIdentity (E := E) k) ξ) * (m ξ * (𝓕 φ) ξ))
        atTop (𝓝 (∫ ξ, m ξ * (𝓕 φ) ξ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun ξ => ‖m ξ * (𝓕 φ) ξ‖)
    · refine Eventually.of_forall (fun k => ?_)
      have hcont : Continuous (fun ξ : E => 𝓕 (approximateIdentity (E := E) k) ξ) :=
        VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner
          (approximateIdentity_integrable k)
      exact hcont.aestronglyMeasurable.mul hf.aestronglyMeasurable
    · refine Eventually.of_forall (fun k => ae_of_all _ (fun ξ => ?_))
      rw [norm_mul, approximateIdentity_fourier, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      apply mul_le_of_le_one_left (norm_nonneg _)
      exact Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity))
    · exact hf.norm
    · refine ae_of_all _ (fun ξ => ?_)
      have ht := (approximateIdentity_fourier_tendsto ξ).mul_const (m ξ * (𝓕 φ) ξ)
      rwa [one_mul] at ht
  have heq (k : ℕ) :
      (∫ ξ : E, 𝓕 (approximateIdentity (E := E) k) ξ * (m ξ * (𝓕 φ) ξ)) =
        ∫ x, g' k x * φ x := by
    calc
      _ = ∫ ξ, 𝓕 (g k) ξ * (𝓕 φ) ξ := by
        apply integral_congr_ae
        filter_upwards [hfg k] with ξ hx
        rw [hx]
        ring
      _ = ∫ x, g k x * 𝓕 ((𝓕 φ : 𝓢(E, ℂ)) : E → ℂ) x :=
        fourier_pair (hg k) (𝓕 φ).integrable
      _ = ∫ x, g k x * φ (-x) := by
        apply integral_congr_ae
        filter_upwards with x
        congr 1
        calc
          _ = (𝓕⁻ ((𝓕 φ : 𝓢(E, ℂ)) : E → ℂ)) (-x) := by
            rw [Real.fourierInv_eq_fourier_neg, neg_neg]
          _ = φ (-x) := by
            rw [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]
      _ = ∫ x, g' k x * φ x := by
        rw [← integral_neg_eq_self (fun x => g k x * φ (-x))]
        simp [g']
  exact tendsto_nhds_unique ((hdom.mono_left (Ultrafilter.of_le _)).congr heq) (hlim φ)

private noncomputable def measureFourier (p : FiniteMeasure E) : E → ℂ :=
  VectorFourier.fourierIntegral Real.fourierChar (p : Measure E) (innerₗ E) (fun _ => 1)

private noncomputable def reflectMeasure (p : FiniteMeasure E) : FiniteMeasure E :=
  p.map (fun x : E => -x)

omit [FiniteDimensional ℝ E] in
private theorem reflect_fourier (p : FiniteMeasure E) :
    measureFourier (reflectMeasure p) =
      VectorFourier.fourierIntegral Real.fourierChar (p : Measure E) (-innerₗ E)
        (fun _ => 1) := by
  funext y
  have he : MeasurableEmbedding (fun x : E => -x) := (MeasurableEquiv.neg E).measurableEmbedding
  simp only [measureFourier, reflectMeasure, FiniteMeasure.toMeasure_map,
    VectorFourier.fourierIntegral, he.integral_map, LinearMap.neg_apply, neg_neg,
    innerₗ_apply_apply, inner_neg_left]

private theorem measure_fourier_pair (p : FiniteMeasure E) (φ : 𝓢(E, ℂ)) :
    (∫ ξ, measureFourier (reflectMeasure p) ξ * (𝓕 φ) ξ) =
      ∫ x, φ x ∂(p : Measure E) := by
  rw [reflect_fourier]
  have hs : (-innerₗ E).flip = -innerₗ E := by
    ext x y
    simp [real_inner_comm]
  have ht : Continuous (fun z : E × E => (-innerₗ E) z.1 z.2) := continuous_inner.neg
  have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip (mul ℂ ℂ)
    (L := -innerₗ E) (ν := (volume : Measure E)) Real.continuous_fourierChar ht
    (integrable_const (1 : ℂ) (μ := (p : Measure E))) (𝓕 φ).integrable
  calc
    _ = ∫ x, (𝓕⁻ ((𝓕 φ : 𝓢(E, ℂ)) : E → ℂ)) x ∂(p : Measure E) := by
      change _ = ∫ x, VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ E)
        (⇑(𝓕 φ : 𝓢(E, ℂ))) x ∂(p : Measure E)
      simpa only [ContinuousLinearMap.mul_apply', hs, one_mul] using h
    _ = _ := by rw [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]

omit [FiniteDimensional ℝ E] in
private theorem measureFourier_continuous (p : FiniteMeasure E) :
    Continuous (measureFourier p) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner
    (integrable_const _)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem measureFourier_le (p : FiniteMeasure E) (ξ : E) :
    ‖measureFourier p ξ‖ ≤ (p : Measure E).real Set.univ := by
  simpa only [measureFourier, norm_one, integral_const, smul_eq_mul, mul_one] using
    (VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar (p : Measure E)
      (innerₗ E) (fun _ => (1 : ℂ)) ξ)

-- Fourier inversion on the tests identifies the symbol almost everywhere.
private theorem frequency_agreement {m : E → ℂ} (hm : MemLp m ∞ volume)
    {p q r s : FiniteMeasure E}
    (h : ∀ φ : 𝓢(E, ℂ), (∫ ξ, m ξ * (𝓕 φ) ξ) = measureIntegral p q r s φ) :
    ∀ᵐ ξ ∂(volume : Measure E), m ξ =
      measureFourier (reflectMeasure p) ξ - measureFourier (reflectMeasure q) ξ +
        Complex.I * (measureFourier (reflectMeasure r) ξ - measureFourier (reflectMeasure s) ξ) := by
  let A := measureFourier (reflectMeasure p)
  let B := measureFourier (reflectMeasure q)
  let C := measureFourier (reflectMeasure r)
  let D := measureFourier (reflectMeasure s)
  have hcont : Continuous (fun ξ => A ξ - B ξ + Complex.I * (C ξ - D ξ)) :=
    ((measureFourier_continuous _).sub (measureFourier_continuous _)).add
      (continuous_const.mul ((measureFourier_continuous _).sub (measureFourier_continuous _)))
  change ∀ᵐ ξ ∂(volume : Measure E), m ξ = A ξ - B ξ + Complex.I * (C ξ - D ξ)
  apply ae_eq_of_integral_contDiff_smul_eq (hm.locallyIntegrable (by simp))
    hcont.locallyIntegrable
  intro f hf hfc
  have hc : HasCompactSupport (fun x => (f x : ℂ)) := hfc.comp_left Complex.ofReal_zero
  let ψ := hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hf)
  let φ := 𝓕⁻ ψ
  have hh : 𝓕 φ = ψ := FourierTransform.fourier_fourierInv_eq ψ
  have hp' : (∫ ξ, A ξ * ψ ξ) = ∫ x, φ x ∂(p : Measure E) := by
    simpa only [hh] using measure_fourier_pair p φ
  have hq' : (∫ ξ, B ξ * ψ ξ) = ∫ x, φ x ∂(q : Measure E) := by
    simpa only [hh] using measure_fourier_pair q φ
  have hr' : (∫ ξ, C ξ * ψ ξ) = ∫ x, φ x ∂(r : Measure E) := by
    simpa only [hh] using measure_fourier_pair r φ
  have hs' : (∫ ξ, D ξ * ψ ξ) = ∫ x, φ x ∂(s : Measure E) := by
    simpa only [hh] using measure_fourier_pair s φ
  have hi (μ : FiniteMeasure E) : Integrable (fun ξ => measureFourier μ ξ * ψ ξ) :=
    ψ.integrable.bdd_mul (measureFourier_continuous μ).aestronglyMeasurable
      (ae_of_all _ (measureFourier_le μ))
  have hL : (∫ x, f x • m x) = ∫ x, m x * (𝓕 φ) x := by
    rw [hh]
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by change (f x : ℂ) * m x = m x * (f x : ℂ); ring)
  have hR : (∫ x, f x • (A x - B x + Complex.I * (C x - D x))) =
      (∫ x, A x * ψ x - B x * ψ x + Complex.I * (C x * ψ x - D x * ψ x)) := by
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by
      change (f x : ℂ) * (A x - B x + Complex.I * (C x - D x)) =
        A x * (f x : ℂ) - B x * (f x : ℂ) + Complex.I * (C x * (f x : ℂ) - D x * (f x : ℂ))
      ring)
  have hA : Integrable (fun ξ => A ξ * ψ ξ) := hi _
  have hB : Integrable (fun ξ => B ξ * ψ ξ) := hi _
  have hC : Integrable (fun ξ => C ξ * ψ ξ) := hi _
  have hD : Integrable (fun ξ => D ξ * ψ ξ) := hi _
  have hAB : Integrable (fun x => A x * ψ x - B x * ψ x) := hA.sub hB
  have hCD : Integrable (fun x => Complex.I * (C x * ψ x - D x * ψ x)) :=
    (hC.sub hD).const_mul Complex.I
  rw [hL, h φ, hR, integral_add hAB hCD, integral_const_mul,
    integral_sub hA hB, integral_sub hC hD, hp', hq', hr', hs']
  rfl

private noncomputable def convolve (p : FiniteMeasure E) (f : E → ℂ) (x : E) : ℂ :=
  ∫ y, f (x - y) ∂(p : Measure E)

private theorem convolution_integrable_product (p : FiniteMeasure E) {f : E → ℂ}
    (hf : Integrable f) :
    Integrable (fun z : E × E => f (z.1 - z.2)) (volume.prod (p : Measure E)) := by
  simpa only [ContinuousLinearMap.mul_apply', one_mul] using
    (integrable_const (1 : ℂ) (μ := (p : Measure E))).convolution_integrand (mul ℂ ℂ) hf

private theorem convolution_integrable (p : FiniteMeasure E) {f : E → ℂ}
    (hf : Integrable f) : Integrable (convolve p f) :=
  (convolution_integrable_product p hf).integral_prod_left

private theorem convolution_bound (p : FiniteMeasure E) {f : E → ℂ} (hf : Integrable f) :
    (∫ x, ‖convolve p f x‖) ≤ (p : Measure E).real Set.univ * (∫ x, ‖f x‖) := by
  have hprod := convolution_integrable_product p hf
  calc
    _ ≤ ∫ x, ∫ y, ‖f (x - y)‖ ∂(p : Measure E) :=
      integral_mono (convolution_integrable p hf).norm hprod.integral_norm_prod_left
        (fun _ => norm_integral_le_integral_norm _)
    _ = _ := by
      rw [integral_integral_swap hprod.norm]
      simp_rw [integral_sub_right_eq_self (fun x => ‖f x‖), integral_const, smul_eq_mul]

private theorem convolution_fourier (p : FiniteMeasure E) {f : E → ℂ} (hf : Integrable f)
    (ξ : E) : 𝓕 (convolve p f) ξ = measureFourier p ξ * 𝓕 f ξ := by
  have hprod := convolution_integrable_product p hf
  have hint : Integrable (fun z : E × E => 𝐞 (-⟪z.1, ξ⟫) • f (z.1 - z.2))
      (volume.prod (p : Measure E)) := by
    refine hprod.mono ?_ (ae_of_all _ (fun _ => by simp))
    have hchar : Continuous (fun z : E × E => 𝐞 (-⟪z.1, ξ⟫)) :=
      Real.continuous_fourierChar.comp (continuous_inner.comp
        (continuous_fst.prodMk continuous_const)).neg
    exact hchar.aestronglyMeasurable.smul hprod.aestronglyMeasurable
  calc
    _ = ∫ x, ∫ y, 𝐞 (-⟪x, ξ⟫) • f (x - y) ∂(p : Measure E) := by
      simp only [Real.fourier_eq, convolve, Circle.smul_def, integral_smul]
    _ = ∫ y, 𝓕 (fun x => f (x - y)) ξ ∂(p : Measure E) := integral_integral_swap hint
    _ = ∫ y, (𝐞 (-⟪y, ξ⟫) : ℂ) * 𝓕 f ξ ∂(p : Measure E) := by
      apply integral_congr_ae
      filter_upwards with y
      change VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ E)
        (fun x => f (x - y)) ξ = _ * VectorFourier.fourierIntegral Real.fourierChar volume
          (innerₗ E) f ξ
      simpa only [sub_eq_add_neg, Function.comp_def, innerₗ_apply_apply, inner_neg_left,
        Circle.smul_def, smul_eq_mul] using
        congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
          (innerₗ E) f (-y)) ξ
    _ = _ := by
      rw [integral_mul_const]
      simp only [measureFourier, VectorFourier.fourierIntegral, innerₗ_apply_apply, Circle.smul_def, smul_eq_mul, mul_one]

private theorem fourier_sub {f g : E → ℂ} (hf : Integrable f) (hg : Integrable g) (ξ : E) :
    𝓕 (fun x => f x - g x) ξ = 𝓕 f ξ - 𝓕 g ξ := by
  simp only [Real.fourier_eq, smul_sub]
  exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).2 hf)
    ((Real.fourierIntegral_convergent_iff ξ).2 hg)

private theorem fourier_add {f g : E → ℂ} (hf : Integrable f) (hg : Integrable g) (ξ : E) :
    𝓕 (fun x => f x + g x) ξ = 𝓕 f ξ + 𝓕 g ξ := by
  simp only [Real.fourier_eq, smul_add]
  exact integral_add ((Real.fourierIntegral_convergent_iff ξ).2 hf)
    ((Real.fourierIntegral_convergent_iff ξ).2 hg)

private theorem measure_implies_bounded {m : E → ℂ} (hm : MemLp m ∞ volume)
    (h : HasMeasureParts m) : BoundedOnL1 m := by
  obtain ⟨p, q, r, s, h⟩ := h
  have hfreq := frequency_agreement hm h
  let P := reflectMeasure p
  let Q := reflectMeasure q
  let R := reflectMeasure r
  let S := reflectMeasure s
  let mass (t : FiniteMeasure E) := (t : Measure E).real Set.univ
  refine ⟨mass P + mass Q + mass R + mass S, by dsimp [mass]; positivity, fun f hf => ?_⟩
  let a := convolve P f
  let b := convolve Q f
  let c := convolve R f
  let d := convolve S f
  let g := fun x => a x - b x + Complex.I * (c x - d x)
  have ha : Integrable a := convolution_integrable P hf
  have hb : Integrable b := convolution_integrable Q hf
  have hc : Integrable c := convolution_integrable R hf
  have hd : Integrable d := convolution_integrable S hf
  have hg : Integrable g := (ha.sub hb).add ((hc.sub hd).const_mul _)
  refine ⟨g, hg, ?_, ?_⟩
  · calc
      (∫ x, ‖g x‖) ≤ ∫ x, ‖a x‖ + ‖b x‖ + (‖c x‖ + ‖d x‖) := by
        apply integral_mono hg.norm ((ha.norm.add hb.norm).add (hc.norm.add hd.norm))
        intro x
        unfold g
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I, one_mul]
        exact add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
      _ = (∫ x, ‖a x‖) + (∫ x, ‖b x‖) + ((∫ x, ‖c x‖) + (∫ x, ‖d x‖)) := by
        have hab : Integrable (fun x => ‖a x‖ + ‖b x‖) := ha.norm.add hb.norm
        have hcd : Integrable (fun x => ‖c x‖ + ‖d x‖) := hc.norm.add hd.norm
        rw [integral_add hab hcd, integral_add ha.norm hb.norm, integral_add hc.norm hd.norm]
      _ ≤ (mass P + mass Q + mass R + mass S) * (∫ x, ‖f x‖) := by
        simp only [add_mul]
        exact add_le_add (add_le_add (convolution_bound P hf) (convolution_bound Q hf))
          (add_le_add (convolution_bound R hf) (convolution_bound S hf)) |>.trans_eq (by ring)
  · filter_upwards [hfreq] with ξ hξ
    change m ξ = measureFourier P ξ - measureFourier Q ξ +
      Complex.I * (measureFourier R ξ - measureFourier S ξ) at hξ
    unfold g
    have hab : Integrable (fun x => a x - b x) := ha.sub hb
    have hcd : Integrable (fun x => Complex.I * (c x - d x)) := (hc.sub hd).const_mul _
    rw [fourier_add hab hcd, fourier_sub ha hb]
    have hI : 𝓕 (fun x => Complex.I * (c x - d x)) ξ =
        Complex.I * 𝓕 (fun x => c x - d x) ξ :=
      congrFun (VectorFourier.fourierIntegral_const_smul Real.fourierChar volume
        (innerₗ E) (fun x => c x - d x) Complex.I) ξ
    rw [hI, fourier_sub hc hd]
    change 𝓕 (convolve P f) ξ - 𝓕 (convolve Q f) ξ +
        Complex.I * (𝓕 (convolve R f) ξ - 𝓕 (convolve S f) ξ) = _
    rw [convolution_fourier P hf, convolution_fourier Q hf, convolution_fourier R hf,
      convolution_fourier S hf, hξ]
    ring

-- Jordan decomposition relates the positive measures used in the proof to the complex measure.
private noncomputable def phaseMeasure (p : FiniteMeasure E) (z : ℂ) : ComplexMeasure E :=
  (p : Measure E).withDensityᵥ (fun _ => z)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem phaseMeasure_apply (p : FiniteMeasure E) (z : ℂ) {A : Set E}
    (hA : MeasurableSet A) : phaseMeasure p z A = ((p : Measure E).real A : ℂ) * z := by
  rw [phaseMeasure, withDensityᵥ_apply (integrable_const _) hA, setIntegral_const]
  rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem phaseMeasure_variation (p : FiniteMeasure E) {z : ℂ} (hz : ‖z‖ = 1) :
    (phaseMeasure p z).variation = (p : Measure E) := by
  rw [phaseMeasure, Measure.variation_withDensityᵥ (integrable_const _)]
  have h : (fun _ : E => ‖z‖ₑ) = (1 : E → ℝ≥0∞) := by
    funext x
    rw [← ofReal_norm, hz]
    simp
  rw [h, withDensity_one]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem integral_phaseMeasure (p : FiniteMeasure E) {z : ℂ} (hz : ‖z‖ = 1)
    {f : E → ℂ} (hf : Integrable f (p : Measure E)) :
    (phaseMeasure p z).integral f (mul ℝ ℂ) = z * ∫ x, f x ∂(p : Measure E) := by
  let μ := phaseMeasure p z
  have hv : μ.variation = (p : Measure E) := phaseMeasure_variation p hz
  let : IsFiniteMeasure μ.variation := by rw [hv]; infer_instance
  have hi {g : E → ℂ} (hg : Integrable g (p : Measure E)) : μ.Integrable g := by
    rwa [VectorMeasure.Integrable, hv]
  apply hf.induction (P := fun g => μ.integral g (mul ℝ ℂ) = z * ∫ x, g x ∂(p : Measure E))
  · intro c A hA _
    have hval : μ A = ((p : Measure E).real A : ℂ) * z := phaseMeasure_apply p z hA
    rw [VectorMeasure.integral_indicator_const c hA,
      MeasureTheory.integral_indicator_const c hA, hval]
    simp only [ContinuousLinearMap.mul_apply', Complex.real_smul]
    ring
  · intro f₁ f₂ _ h₁ h₂ eq₁ eq₂
    rw [VectorMeasure.integral_add (hi h₁) (hi h₂), integral_add' h₁ h₂, eq₁, eq₂, mul_add]
  · have h₁ : Continuous (fun g : E →₁[(p : Measure E)] ℂ => μ.integral g (mul ℝ ℂ)) := by
      rw [← hv]
      exact VectorMeasure.continuous_integral
    exact isClosed_eq h₁ (continuous_const.mul MeasureTheory.continuous_integral)
  · intro f₁ f₂ heq _ he
    have he' : f₁ =ᵐ[μ.variation] f₂ := by rwa [hv]
    rw [← VectorMeasure.integral_congr_ae he', ← integral_congr_ae heq]
    exact he

private noncomputable def fromParts (p q r s : FiniteMeasure E) : ComplexMeasure E :=
  (phaseMeasure p 1 - phaseMeasure q 1) + (phaseMeasure r Complex.I - phaseMeasure s Complex.I)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem fromParts_finite (p q r s : FiniteMeasure E) :
    IsFiniteMeasure (fromParts p q r s).variation := by
  have h₁ : (phaseMeasure p 1 - phaseMeasure q 1).variation ≤
      (p : Measure E) + (q : Measure E) := by
    simpa only [phaseMeasure_variation p norm_one, phaseMeasure_variation q norm_one]
      using (VectorMeasure.variation_sub_le (μ := phaseMeasure p 1) (ν := phaseMeasure q 1))
  have h₂ : (phaseMeasure r Complex.I - phaseMeasure s Complex.I).variation ≤
      (r : Measure E) + (s : Measure E) := by
    simpa only [phaseMeasure_variation r Complex.norm_I, phaseMeasure_variation s Complex.norm_I]
      using (VectorMeasure.variation_sub_le (μ := phaseMeasure r Complex.I)
        (ν := phaseMeasure s Complex.I))
  have h₃ : (fromParts p q r s).variation ≤
      ((p : Measure E) + (q : Measure E)) + ((r : Measure E) + (s : Measure E)) :=
    VectorMeasure.variation_add_le.trans (add_le_add h₁ h₂)
  exact ⟨(h₃ Set.univ).trans_lt (measure_lt_top _ _)⟩

omit [FiniteDimensional ℝ E] in
private theorem integral_fromParts (p q r s : FiniteMeasure E) (φ : 𝓢(E, ℂ)) :
    (fromParts p q r s).integral φ (mul ℝ ℂ) = measureIntegral p q r s φ := by
  have hf (t : FiniteMeasure E) : Integrable (⇑φ) (t : Measure E) :=
    Integrable.of_bound φ.continuous.aestronglyMeasurable (SchwartzMap.seminorm ℝ 0 0 φ)
      (ae_of_all _ (SchwartzMap.norm_le_seminorm ℝ φ))
  have hi (t : FiniteMeasure E) {z : ℂ} (hz : ‖z‖ = 1) : (phaseMeasure t z).Integrable (⇑φ) := by
    rw [VectorMeasure.Integrable, phaseMeasure_variation t hz]
    exact hf t
  have hp := hi p (norm_one : ‖(1 : ℂ)‖ = 1)
  have hq := hi q (norm_one : ‖(1 : ℂ)‖ = 1)
  have hr := hi r Complex.norm_I
  have hs := hi s Complex.norm_I
  rw [fromParts, VectorMeasure.integral_add_vectorMeasure (hp.sub_vectorMeasure hq)
    (hr.sub_vectorMeasure hs), VectorMeasure.integral_sub_vectorMeasure hp hq,
    VectorMeasure.integral_sub_vectorMeasure hr hs, integral_phaseMeasure p norm_one (hf p),
    integral_phaseMeasure q norm_one (hf q), integral_phaseMeasure r Complex.norm_I (hf r),
    integral_phaseMeasure s Complex.norm_I (hf s), measureIntegral]
  ring

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem exists_parts (μ : ComplexMeasure E) :
    ∃ p q r s : FiniteMeasure E, μ = fromParts p q r s := by
  let P := (ComplexMeasure.re μ).toJordanDecomposition
  let Q := (ComplexMeasure.im μ).toJordanDecomposition
  let p : FiniteMeasure E := ⟨P.posPart, inferInstance⟩
  let q : FiniteMeasure E := ⟨P.negPart, inferInstance⟩
  let r : FiniteMeasure E := ⟨Q.posPart, inferInstance⟩
  let s : FiniteMeasure E := ⟨Q.negPart, inferInstance⟩
  refine ⟨p, q, r, s, ?_⟩
  ext1 A hA
  have hr : (μ A).re = P.posPart.real A - P.negPart.real A :=
    (ComplexMeasure.re μ).apply_eq_posPart_real_sub_negPart_real hA
  have hi : (μ A).im = Q.posPart.real A - Q.negPart.real A :=
    (ComplexMeasure.im μ).apply_eq_posPart_real_sub_negPart_real hA
  change μ A = (fromParts p q r s) A
  simp only [fromParts, add_apply, sub_apply]
  rw [phaseMeasure_apply p 1 hA, phaseMeasure_apply q 1 hA,
    phaseMeasure_apply r Complex.I hA, phaseMeasure_apply s Complex.I hA]
  apply Complex.ext
  · simpa [p, q, Complex.mul_re] using hr
  · simpa [r, s, Complex.mul_im] using hi

private theorem measure_iff_parts {m : E → ℂ} :
    FourierIsFiniteMeasure m ↔ HasMeasureParts m := by
  constructor
  · rintro ⟨μ, -, hμ⟩
    obtain ⟨p, q, r, s, rfl⟩ := exists_parts μ
    exact ⟨p, q, r, s, fun φ => (hμ φ).trans (integral_fromParts p q r s φ)⟩
  · rintro ⟨p, q, r, s, h⟩
    exact ⟨fromParts p q r s, fromParts_finite p q r s,
      fun φ => (h φ).trans (integral_fromParts p q r s φ).symm⟩

end Mo462741Proof

theorem OMA.solution : type_of% @OMA.S_mo_462741.main := by
  intro n hn m hm
  exact (Iff.intro (Mo462741Proof.bounded_implies_measure hm)
    (Mo462741Proof.measure_implies_bounded hm)).trans Mo462741Proof.measure_iff_parts.symm
