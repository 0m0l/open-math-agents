import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1_H1_R1_H4_R4_H2_R1_H1_R1

/-!
Proof of `NLSCritical.NLS_apriori.R1.H2.R1.H1.R1.H1.R1.H4.R4.H2.R1.H1.R1.H1.R1.H1.R1.H2` (Pointwise residual gradient representation `Fe` and `B8` Duhamel triangle splits).
Credit: @ssydyc2
-/

namespace ResidualFeProof

open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace
open scoped ENNReal ContDiff InnerProductSpace Laplacian Topology

section SchrodingerPropagator

open EuclideanGeometry FourierTransform
open scoped RealInnerProductSpace InnerProductSpace

abbrev R3 := EuclideanSpace ℝ (Fin 3)
noncomputable abbrev L2R3 := Lp (α := R3) ℂ 2 (volume : Measure R3)

/-- The Fourier multiplier `ξ ↦ exp(-4 π² i t ‖ξ‖²)` of the free Schrödinger group `e^{i t Δ}`. -/
noncomputable def schrodMult (t : ℝ) (ξ : R3) : ℂ :=
  Complex.exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I)

lemma norm_schrodMult (t : ℝ) (ξ : R3) : ‖schrodMult t ξ‖ = 1 := by
  unfold schrodMult
  exact Complex.norm_exp_ofReal_mul_I _

lemma measurable_schrodMult (t : ℝ) : Measurable (schrodMult t) := by
  unfold schrodMult
  exact Complex.continuous_exp.measurable.comp
    ((Complex.continuous_ofReal.measurable.comp
      ((measurable_const.mul (continuous_norm.measurable.pow_const 2)).neg)).mul measurable_const)

lemma continuous_schrodMult (t : ℝ) : Continuous (schrodMult t) := by
  unfold schrodMult
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp
      ((continuous_const.mul (continuous_norm.pow 2)).neg)).mul continuous_const)

lemma schrodMult_zero (ξ : R3) : schrodMult 0 ξ = 1 := by
  simp [schrodMult]

lemma schrodMult_add (t s : ℝ) (ξ : R3) :
    schrodMult (t + s) ξ = schrodMult t ξ * schrodMult s ξ := by
  simp only [schrodMult, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma conj_schrodMult (t : ℝ) (ξ : R3) :
    starRingEnd ℂ (schrodMult t ξ) = schrodMult (-t) ξ := by
  simp only [schrodMult, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

lemma memLp_schrodMult_mul (t : ℝ) (g : L2R3) :
    MemLp (fun ξ => schrodMult t ξ * (g : R3 → ℂ) ξ) 2 volume := by
  refine (Lp.memLp g).mono ?_ ?_
  · exact (measurable_schrodMult t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
  · exact Eventually.of_forall fun ξ => by rw [norm_mul, norm_schrodMult, one_mul]

/-- Pointwise multiplication by `schrodMult t` as a linear isometry on `L²(ℝ³)`. -/
noncomputable def schrodMultL2 (t : ℝ) : L2R3 →ₗᵢ[ℂ] L2R3 where
  toFun g := (memLp_schrodMult_mul t g).toLp (fun ξ => schrodMult t ξ * (g : R3 → ℂ) ξ)
  map_add' g₁ g₂ := by
    apply Lp.ext
    filter_upwards [(memLp_schrodMult_mul t (g₁ + g₂)).coeFn_toLp,
      (memLp_schrodMult_mul t g₁).coeFn_toLp, (memLp_schrodMult_mul t g₂).coeFn_toLp,
      Lp.coeFn_add g₁ g₂,
      Lp.coeFn_add ((memLp_schrodMult_mul t g₁).toLp _) ((memLp_schrodMult_mul t g₂).toLp _)] with ξ h1 h2 h3 h4 h5
    rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]
  map_smul' c g := by
    apply Lp.ext
    filter_upwards [(memLp_schrodMult_mul t (c • g)).coeFn_toLp,
      (memLp_schrodMult_mul t g).coeFn_toLp,
      Lp.coeFn_smul c g,
      Lp.coeFn_smul c ((memLp_schrodMult_mul t g).toLp _)] with ξ h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  norm_map' g := by
    simp only [Lp.norm_def, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    refine (eLpNorm_congr_ae (memLp_schrodMult_mul t g).coeFn_toLp).trans ?_
    refine eLpNorm_congr_norm_ae (Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, norm_schrodMult, one_mul]

lemma schrodMultL2_coeFn (t : ℝ) (g : L2R3) :
    (schrodMultL2 t g : R3 → ℂ) =ᵐ[volume] fun ξ => schrodMult t ξ * (g : R3 → ℂ) ξ :=
  (memLp_schrodMult_mul t g).coeFn_toLp

lemma schrodMultL2_zero (g : L2R3) : schrodMultL2 0 g = g := by
  apply Lp.ext
  filter_upwards [schrodMultL2_coeFn 0 g] with ξ hξ
  rw [hξ, schrodMult_zero, one_mul]

lemma schrodMultL2_comp (t s : ℝ) (g : L2R3) :
    schrodMultL2 t (schrodMultL2 s g) = schrodMultL2 (t + s) g := by
  apply Lp.ext
  filter_upwards [schrodMultL2_coeFn t (schrodMultL2 s g), schrodMultL2_coeFn s g,
    schrodMultL2_coeFn (t + s) g] with ξ h1 h2 h3
  rw [h1, h2, h3, schrodMult_add, mul_assoc]

lemma inner_schrodMultL2 (t : ℝ) (g₁ g₂ : L2R3) :
    inner ℂ (schrodMultL2 t g₁) g₂ = inner ℂ g₁ (schrodMultL2 (-t) g₂) := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [schrodMultL2_coeFn t g₁, schrodMultL2_coeFn (-t) g₂] with ξ h1 h2
  rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, map_mul, conj_schrodMult]
  ring

/-- The free Schrödinger propagator `e^{i t Δ}` as a linear isometry on `L²(ℝ³)`. -/
noncomputable def schrodL2 (t : ℝ) : L2R3 →ₗᵢ[ℂ] L2R3 :=
  ((Lp.fourierTransformₗᵢ R3 ℂ).symm.toLinearIsometry.comp (schrodMultL2 t)).comp
    (Lp.fourierTransformₗᵢ R3 ℂ).toLinearIsometry

lemma schrodL2_zero (f : L2R3) : schrodL2 0 f = f := by
  simp [schrodL2, schrodMultL2_zero]

lemma schrodL2_comp (t s : ℝ) (f : L2R3) :
    schrodL2 t (schrodL2 s f) = schrodL2 (t + s) f := by
  simp [schrodL2, schrodMultL2_comp]

lemma inner_schrodL2 (t : ℝ) (f g : L2R3) :
    inner ℂ (schrodL2 t f) g = inner ℂ f (schrodL2 (-t) g) := by
  have h1 : schrodL2 t f = (Lp.fourierTransformₗᵢ R3 ℂ).symm
      (schrodMultL2 t (Lp.fourierTransformₗᵢ R3 ℂ f)) := rfl
  have h2 : schrodL2 (-t) g = (Lp.fourierTransformₗᵢ R3 ℂ).symm
      (schrodMultL2 (-t) (Lp.fourierTransformₗᵢ R3 ℂ g)) := rfl
  rw [h1, h2, ← (Lp.fourierTransformₗᵢ R3 ℂ).inner_map_map,
    LinearIsometryEquiv.apply_symm_apply, inner_schrodMultL2,
    ← (Lp.fourierTransformₗᵢ R3 ℂ).symm.inner_map_map,
    LinearIsometryEquiv.symm_apply_apply]

open Classical in
/-- Function-level Schrödinger propagator on `R3 → ℂ` (zero outside `L²`). -/
noncomputable def schrodFun (t : ℝ) (f : R3 → ℂ) : R3 → ℂ :=
  if h : MemLp f 2 volume then (schrodL2 t (h.toLp f) : R3 → ℂ) else 0

lemma schrodFun_of_memLp (t : ℝ) {f : R3 → ℂ} (hf : MemLp f 2 volume) :
    schrodFun t f = (schrodL2 t (hf.toLp f) : R3 → ℂ) := by
  simp [schrodFun, hf]

lemma aestronglyMeasurable_schrodFun (t : ℝ) (f : R3 → ℂ) :
    AEStronglyMeasurable (schrodFun t f) volume := by
  by_cases h : MemLp f 2 volume
  · rw [schrodFun_of_memLp t h]; exact Lp.aestronglyMeasurable _
  · simp [schrodFun, h]; exact aestronglyMeasurable_zero

lemma schrodFun_L2_isometry (t : ℝ) {f : R3 → ℂ} (hf : MemLp f 2 volume) :
    ∫⁻ x, ENNReal.ofReal (‖schrodFun t f x‖ ^ 2) = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) := by
  rw [schrodFun_of_memLp t hf]
  have hnorm : ‖schrodL2 t (hf.toLp f)‖ = ‖hf.toLp f‖ := (schrodL2 t).norm_map _
  have hsq : ∀ g : L2R3, ∫⁻ x, ENNReal.ofReal (‖(g : R3 → ℂ) x‖ ^ 2) =
      ENNReal.ofReal (‖g‖ ^ 2) := fun g => by
    have he := Lp.norm_def g
    have h2 : eLpNorm (g : R3 → ℂ) 2 volume =
        (∫⁻ x, ENNReal.ofReal (‖(g : R3 → ℂ) x‖ ^ 2)) ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_ofNat]
      congr 1
      refine lintegral_congr fun x => ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        rpow_two]
    have hfin : eLpNorm (g : R3 → ℂ) 2 volume ≠ ⊤ := Lp.eLpNorm_ne_top g
    rw [he, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin,
      h2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [hsq, hnorm, ← hsq]
  refine lintegral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

lemma schrodFun_add_ae (t : ℝ) {f₁ f₂ : R3 → ℂ} (h₁ : MemLp f₁ 2 volume) (h₂ : MemLp f₂ 2 volume) :
    ∀ᵐ x, ‖schrodFun t (f₁ + f₂) x‖ ≤ ‖schrodFun t f₁ x‖ + ‖schrodFun t f₂ x‖ := by
  have h12 : MemLp (f₁ + f₂) 2 volume := h₁.add h₂
  rw [schrodFun_of_memLp t h12, schrodFun_of_memLp t h₁, schrodFun_of_memLp t h₂]
  have hto : h12.toLp (f₁ + f₂) = h₁.toLp f₁ + h₂.toLp f₂ := by
    apply Lp.ext
    filter_upwards [h12.coeFn_toLp, Lp.coeFn_add (h₁.toLp f₁) (h₂.toLp f₂),
      h₁.coeFn_toLp, h₂.coeFn_toLp] with x ha hb hc hd
    rw [ha, hb, Pi.add_apply, Pi.add_apply, hc, hd]
  rw [hto, map_add]
  filter_upwards [Lp.coeFn_add (schrodL2 t (h₁.toLp f₁)) (schrodL2 t (h₂.toLp f₂))] with x hx
  rw [hx, Pi.add_apply]
  exact norm_add_le _ _

lemma norm_fourierChar_coe (r : ℝ) : ‖(Real.fourierChar r : ℂ)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (Real.fourierChar r).2

/-- On `L¹ ∩ L²`, the `L²` Fourier transform agrees a.e. with the integral Fourier transform `𝓕 f`. -/
lemma fourierL2_eq_ae_fourier {f : R3 → ℂ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) =ᵐ[volume] 𝓕 f := by
  have hFf_cont : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf1
  have hFf_bdd : ∀ ξ, ‖𝓕 f ξ‖ ≤ ∫ x, ‖f x‖ := fun ξ => by
    rw [Real.fourier_eq]
    calc ‖∫ x, Real.fourierChar (-⟪x, ξ⟫_ℝ) • f x‖
        ≤ ∫ x, ‖Real.fourierChar (-⟪x, ξ⟫_ℝ) • f x‖ := norm_integral_le_integral_norm _
      _ = ∫ x, ‖f x‖ := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp [Circle.smul_def, norm_fourierChar_coe]
  have hdiff_loc : LocallyIntegrable
      (fun ξ => ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) ξ - 𝓕 f ξ) volume :=
    ((Lp.memLp _).locallyIntegrable (by norm_num)).sub hFf_cont.locallyIntegrable
  suffices hzero : (fun ξ => ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) ξ - 𝓕 f ξ) =ᵐ[volume] 0 by
    filter_upwards [hzero] with ξ hξ; exact sub_eq_zero.mp hξ
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff_loc fun g hg_smth hg_supp => ?_
  let ψ : SchwartzMap R3 ℂ :=
    (hg_supp.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg_smth)
  have hψ_apply : ∀ ξ, (ψ : R3 → ℂ) ξ = (g ξ : ℂ) := fun _ => rfl
  have hψ_real : ∀ ξ, starRingEnd ℂ ((ψ : R3 → ℂ) ξ) = (g ξ : ℂ) := fun ξ => by
    rw [hψ_apply, Complex.conj_ofReal]
  have hinner_eq : inner ℂ (ψ.toLp 2 volume) (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f)) =
      ∫ ξ, g ξ • 𝓕 f ξ := by
    have hadj : inner ℂ (ψ.toLp 2 volume) (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f)) =
        inner ℂ ((𝓕⁻ ψ).toLp 2 volume) (hf2.toLp f) := by
      have h1 := (Lp.fourierTransformₗᵢ R3 ℂ).symm.inner_map_map
        (ψ.toLp 2 volume) (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f))
      rw [LinearIsometryEquiv.symm_apply_apply] at h1
      rw [← h1]
      congr 1
      exact SchwartzMap.toLp_fourierInv_eq ψ
    rw [hadj, L2.inner_def]
    have hL2_int : ∫ x, inner ℂ (((𝓕⁻ ψ).toLp 2 volume : R3 → ℂ) x) ((hf2.toLp f : R3 → ℂ) x) =
        ∫ x, starRingEnd ℂ (((𝓕⁻ ψ : SchwartzMap R3 ℂ) : R3 → ℂ) x) * f x := by
      refine integral_congr_ae ?_
      filter_upwards [SchwartzMap.coeFn_toLp (𝓕⁻ ψ) 2 volume, hf2.coeFn_toLp] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, mul_comm]
    rw [hL2_int]
    have hconj_finv : ∀ x, starRingEnd ℂ (((𝓕⁻ ψ : SchwartzMap R3 ℂ) : R3 → ℂ) x) =
        ∫ ξ, Real.fourierChar (-⟪x, ξ⟫_ℝ) • (g ξ : ℂ) := fun x => by
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
      rw [← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp only [Circle.smul_def, smul_eq_mul, map_mul, hψ_real]
      congr 1
      rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
      congr 1; simp [real_inner_comm x ξ, mul_comm, map_ofNat]
    simp_rw [hconj_finv]
    have hprod_int : Integrable (Function.uncurry fun x ξ : R3 =>
        (Real.fourierChar (-⟪x, ξ⟫_ℝ) • (g ξ : ℂ)) * f x) (volume.prod volume) := by
      have hm : AEStronglyMeasurable (Function.uncurry fun x ξ : R3 =>
          (Real.fourierChar (-⟪x, ξ⟫_ℝ) • (g ξ : ℂ)) * f x) (volume.prod volume) := by
        have hc1 : Continuous (fun p : R3 × R3 => Real.fourierChar (-⟪p.1, p.2⟫_ℝ) • (g p.2 : ℂ)) :=
          (Real.continuous_fourierChar.comp (continuous_inner.neg)).smul
            (Complex.continuous_ofReal.comp (hg_smth.continuous.comp continuous_snd))
        exact hc1.aestronglyMeasurable.mul (hf1.aestronglyMeasurable.comp_fst)
      have hdom : Integrable (Function.uncurry fun x ξ : R3 => ‖f x‖ * ‖(g ξ : ℂ)‖) (volume.prod volume) :=
        hf1.norm.mul_prod (ψ.integrable.norm)
      refine hdom.mono' hm (Eventually.of_forall fun ⟨x, ξ⟩ => ?_)
      simp [Function.uncurry, Circle.smul_def, norm_fourierChar_coe, mul_comm]
    have hfub : ∫ x, (∫ ξ, Real.fourierChar (-⟪x, ξ⟫_ℝ) • (g ξ : ℂ)) * f x =
        ∫ ξ, (g ξ : ℂ) * 𝓕 f ξ := by
      have hpull : ∀ x, (∫ ξ, Real.fourierChar (-⟪x, ξ⟫_ℝ) • (g ξ : ℂ)) * f x =
          ∫ ξ, (Real.fourierChar (-⟪x, ξ⟫_ℝ) • (g ξ : ℂ)) * f x :=
        fun x => (integral_mul_const _ _).symm
      simp_rw [hpull]
      rw [integral_integral_swap hprod_int]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [Real.fourier_eq, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Circle.smul_def, smul_eq_mul]; ring
    rw [hfub]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only; rw [Complex.real_smul]
  have hinner_lhs : inner ℂ (ψ.toLp 2 volume) (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f)) =
      ∫ ξ, g ξ • ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) ξ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [SchwartzMap.coeFn_toLp ψ 2 volume] with ξ hξ
    rw [hξ, RCLike.inner_apply, hψ_real, Complex.real_smul, mul_comm]
  have hint1 : Integrable (fun ξ => g ξ • ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) ξ) volume := by
    have h1 : Integrable (fun ξ => (ψ : R3 → ℂ) ξ * ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) ξ) volume :=
      (ψ.memLp 2 volume).integrable_mul (Lp.memLp _)
    refine h1.congr (Eventually.of_forall fun ξ => ?_)
    dsimp only; rw [hψ_apply, Complex.real_smul]
  have hint2 : Integrable (fun ξ => g ξ • 𝓕 f ξ) volume := by
    refine (ψ.integrable.norm.const_mul (∫ x, ‖f x‖)).mono' ?_ ?_
    · exact (hg_smth.continuous.smul hFf_cont).aestronglyMeasurable
    · exact Eventually.of_forall fun ξ => by
        rw [norm_smul, Real.norm_eq_abs, hψ_apply, Complex.norm_real, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hFf_bdd ξ) (abs_nonneg _)
  have hsub_eq : ∫ ξ, g ξ • (((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) ξ - 𝓕 f ξ) =
      (∫ ξ, g ξ • ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) ξ) -
      ∫ ξ, g ξ • 𝓕 f ξ := by
    simp_rw [smul_sub]
    exact integral_sub hint1 hint2
  rw [hsub_eq, ← hinner_lhs, hinner_eq, sub_self]

/-- On `L¹ ∩ L²`, the `L²` inverse Fourier transform agrees a.e. with `𝓕⁻ g`. -/
lemma fourierInvL2_eq_ae_fourierInv {g : R3 → ℂ} (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : L2R3) : R3 → ℂ) =ᵐ[volume] 𝓕⁻ g := by
  have hFg_cont : Continuous (𝓕⁻ g) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂.neg hg1
  have hFg_bdd : ∀ x, ‖𝓕⁻ g x‖ ≤ ∫ ξ, ‖g ξ‖ := fun x => by
    rw [Real.fourierInv_eq]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp [Circle.smul_def, norm_fourierChar_coe]
  have hdiff_loc : LocallyIntegrable
      (fun x => (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : L2R3) : R3 → ℂ) x - 𝓕⁻ g x) volume :=
    ((Lp.memLp _).locallyIntegrable (by norm_num)).sub hFg_cont.locallyIntegrable
  suffices hzero : (fun x => (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : L2R3) : R3 → ℂ) x - 𝓕⁻ g x) =ᵐ[volume] 0 by
    filter_upwards [hzero] with x hx; exact sub_eq_zero.mp hx
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff_loc fun h hh_smth hh_supp => ?_
  let ψ : SchwartzMap R3 ℂ :=
    (hh_supp.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hh_smth)
  have hψ_apply : ∀ x, (ψ : R3 → ℂ) x = (h x : ℂ) := fun _ => rfl
  have hψ_real : ∀ x, starRingEnd ℂ ((ψ : R3 → ℂ) x) = (h x : ℂ) := fun x => Complex.conj_ofReal _
  have hinner_eq : inner ℂ (ψ.toLp 2 volume) ((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g)) =
      ∫ x, h x • 𝓕⁻ g x := by
    have hadj : inner ℂ (ψ.toLp 2 volume) ((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g)) =
        inner ℂ ((𝓕 ψ).toLp 2 volume) (hg2.toLp g) := by
      have h1 := (Lp.fourierTransformₗᵢ R3 ℂ).inner_map_map
        (ψ.toLp 2 volume) ((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g))
      rw [LinearIsometryEquiv.apply_symm_apply] at h1
      rw [← h1]
      congr 1
      exact SchwartzMap.toLp_fourier_eq ψ
    rw [hadj, L2.inner_def]
    have hL2_int : ∫ ξ, inner ℂ (((𝓕 ψ).toLp 2 volume : R3 → ℂ) ξ) ((hg2.toLp g : R3 → ℂ) ξ) =
        ∫ ξ, starRingEnd ℂ (((𝓕 ψ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ) * g ξ := by
      refine integral_congr_ae ?_
      filter_upwards [SchwartzMap.coeFn_toLp (𝓕 ψ) 2 volume, hg2.coeFn_toLp] with ξ h1 h2
      rw [h1, h2, RCLike.inner_apply, mul_comm]
    rw [hL2_int]
    have hconj_f : ∀ ξ, starRingEnd ℂ (((𝓕 ψ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ) =
        ∫ x, Real.fourierChar ⟪x, ξ⟫_ℝ • (h x : ℂ) := fun ξ => by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq, ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Circle.smul_def, smul_eq_mul, map_mul, hψ_real]
      congr 1
      rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
      congr 1; simp [mul_comm, map_ofNat]
    simp_rw [hconj_f]
    have hprod_int : Integrable (Function.uncurry fun ξ x : R3 =>
        (Real.fourierChar ⟪x, ξ⟫_ℝ • (h x : ℂ)) * g ξ) (volume.prod volume) := by
      have hm : AEStronglyMeasurable (Function.uncurry fun ξ x : R3 =>
          (Real.fourierChar ⟪x, ξ⟫_ℝ • (h x : ℂ)) * g ξ) (volume.prod volume) := by
        have hc1 : Continuous (fun p : R3 × R3 => Real.fourierChar ⟪p.2, p.1⟫_ℝ • (h p.2 : ℂ)) :=
          (Real.continuous_fourierChar.comp (continuous_inner.comp (continuous_snd.prodMk continuous_fst))).smul
            (Complex.continuous_ofReal.comp (hh_smth.continuous.comp continuous_snd))
        exact hc1.aestronglyMeasurable.mul (hg1.aestronglyMeasurable.comp_fst)
      have hdom : Integrable (Function.uncurry fun ξ x : R3 => ‖g ξ‖ * ‖(h x : ℂ)‖) (volume.prod volume) :=
        hg1.norm.mul_prod (ψ.integrable.norm)
      refine hdom.mono' hm (Eventually.of_forall fun ⟨ξ, x⟩ => ?_)
      simp [Function.uncurry, Circle.smul_def, norm_fourierChar_coe, mul_comm]
    have hfub : ∫ ξ, (∫ x, Real.fourierChar ⟪x, ξ⟫_ℝ • (h x : ℂ)) * g ξ =
        ∫ x, (h x : ℂ) * 𝓕⁻ g x := by
      have hpull : ∀ ξ, (∫ x, Real.fourierChar ⟪x, ξ⟫_ℝ • (h x : ℂ)) * g ξ =
          ∫ x, (Real.fourierChar ⟪x, ξ⟫_ℝ • (h x : ℂ)) * g ξ :=
        fun ξ => (integral_mul_const _ _).symm
      simp_rw [hpull]
      rw [integral_integral_swap hprod_int]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [Real.fourierInv_eq, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp only [Circle.smul_def, smul_eq_mul, real_inner_comm ξ x]; ring
    rw [hfub]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only; rw [Complex.real_smul]
  have hinner_lhs : inner ℂ (ψ.toLp 2 volume) ((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g)) =
      ∫ x, h x • (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : L2R3) : R3 → ℂ) x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [SchwartzMap.coeFn_toLp ψ 2 volume] with x hx
    rw [hx, RCLike.inner_apply, hψ_real, Complex.real_smul, mul_comm]
  have hint1 : Integrable (fun x => h x • (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : L2R3) : R3 → ℂ) x) volume := by
    have h1 : Integrable (fun x => (ψ : R3 → ℂ) x * (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : L2R3) : R3 → ℂ) x) volume :=
      (ψ.memLp 2 volume).integrable_mul (Lp.memLp _)
    refine h1.congr (Eventually.of_forall fun x => ?_)
    dsimp only; rw [hψ_apply, Complex.real_smul]
  have hint2 : Integrable (fun x => h x • 𝓕⁻ g x) volume := by
    refine (ψ.integrable.norm.const_mul (∫ ξ, ‖g ξ‖)).mono' ?_ ?_
    · exact (hh_smth.continuous.smul hFg_cont).aestronglyMeasurable
    · exact Eventually.of_forall fun x => by
        rw [norm_smul, Real.norm_eq_abs, hψ_apply, Complex.norm_real, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hFg_bdd x) (abs_nonneg _)
  have hsub_eq : ∫ x, h x • ((((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : L2R3) : R3 → ℂ) x - 𝓕⁻ g x) =
      (∫ x, h x • (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : L2R3) : R3 → ℂ) x) -
      ∫ x, h x • 𝓕⁻ g x := by
    simp_rw [smul_sub]
    exact integral_sub hint1 hint2
  rw [hsub_eq, ← hinner_lhs, hinner_eq, sub_self]

/-- 3D Schrödinger dispersive estimate `L¹ → L^∞`:
for `t ≠ 0` and `f ∈ L¹ ∩ L²`, `‖e^{i t Δ} f‖_{L^∞} ≤ (4 π |t|)^{-3/2} ‖f‖_{L¹}`. -/
lemma schrodFun_dispersive_L1_Linf {t : ℝ} (ht : t ≠ 0) {f : R3 → ℂ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    ∀ᵐ x, ‖schrodFun t f x‖ ≤ (4 * π * |t|) ^ (-(3 / 2 : ℝ)) * ∫ y, ‖f y‖ := by
  -- Regularize by Gaussian factor exp(-4 π² ε ‖ξ‖²) with ε = 1/(n+1) → 0
  have hFf_eq : ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) =ᵐ[volume] 𝓕 f :=
    fourierL2_eq_ae_fourier hf1 hf2
  have hFf_L2 : MemLp (𝓕 f) 2 volume := (Lp.memLp _).ae_eq hFf_eq
  have hFf_cont : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf1
  have hFf_bdd : ∀ ξ, ‖𝓕 f ξ‖ ≤ ∫ y, ‖f y‖ := fun ξ => by
    rw [Real.fourier_eq]
    calc ‖∫ y, Real.fourierChar (-⟪y, ξ⟫_ℝ) • f y‖
        ≤ ∫ y, ‖Real.fourierChar (-⟪y, ξ⟫_ℝ) • f y‖ := norm_integral_le_integral_norm _
      _ = ∫ y, ‖f y‖ := by
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          simp [Circle.smul_def, norm_fourierChar_coe]
  let b : ℕ → ℂ := fun n => ((4 * π ^ 2 : ℝ) : ℂ) * (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (t : ℂ) * Complex.I)
  have hb_re : ∀ n : ℕ, 0 < (b n).re := fun n => by
    have hre : (b n).re = 4 * π ^ 2 * (1 / ((n : ℝ) + 1)) := by
      dsimp only [b]
      rw [Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hre]; positivity
  have hb_norm_ge : ∀ n : ℕ, 4 * π ^ 2 * |t| ≤ ‖b n‖ := fun n => by
    dsimp only [b]
    have h1 : ‖((4 * π ^ 2 : ℝ) : ℂ)‖ = 4 * π ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h2 : |t| ≤ ‖(((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
      have him : (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
      calc |t| = |(((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (t : ℂ) * Complex.I).im| := by rw [him]
        _ ≤ ‖(((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := Complex.abs_im_le_norm _
    rw [norm_mul, h1]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  let m : ℕ → R3 → ℂ := fun n ξ => Complex.exp (-(b n) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))
  have hm_norm_le : ∀ n ξ, ‖m n ξ‖ ≤ 1 := fun n ξ => by
    dsimp only [m]
    rw [Complex.norm_exp]
    apply Real.exp_le_one_iff.mpr
    have hre : (-(b n) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)).re = -((b n).re * ‖ξ‖ ^ 2) := by
      rw [mul_comm, Complex.re_ofReal_mul, Complex.neg_re]; ring
    rw [hre]; nlinarith [hb_re n, sq_nonneg ‖ξ‖]
  have hm_int : ∀ n, Integrable (m n) volume := fun n => by
    have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := R3) (hb_re n) 0 0
    simpa [m] using h
  have hm_cont : ∀ n, Continuous (m n) := fun n =>
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_norm.pow 2)))
  let g : ℕ → R3 → ℂ := fun n ξ => m n ξ * 𝓕 f ξ
  have hg1 : ∀ n, Integrable (g n) volume := fun n => by
    refine ((hm_int n).norm.const_mul (∫ y, ‖f y‖)).mono' ?_ ?_
    · exact ((hm_cont n).mul hFf_cont).aestronglyMeasurable
    · exact Eventually.of_forall fun ξ => by
        dsimp only [g]
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hFf_bdd ξ) (norm_nonneg _)
  have hg2 : ∀ n, MemLp (g n) 2 volume := fun n => by
    refine hFf_L2.mono ((hm_cont n).mul hFf_cont).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    dsimp only [g]
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hm_norm_le n ξ)
  -- Pointwise bound on 𝓕⁻ (g n) x via Fubini + fourier_gaussian_innerProductSpace
  have hpoint_bdd : ∀ n x, ‖𝓕⁻ (g n) x‖ ≤ (4 * π * |t|) ^ (-(3 / 2 : ℝ)) * ∫ y, ‖f y‖ := by
    intro n x
    have hprod_int : Integrable (Function.uncurry fun ξ y : R3 =>
        Real.fourierChar ⟪x, ξ⟫_ℝ • (m n ξ * (Real.fourierChar (-⟪y, ξ⟫_ℝ) • f y))) (volume.prod volume) := by
      have hm_meas : AEStronglyMeasurable (Function.uncurry fun ξ y : R3 =>
          Real.fourierChar ⟪x, ξ⟫_ℝ • (m n ξ * (Real.fourierChar (-⟪y, ξ⟫_ℝ) • f y))) (volume.prod volume) := by
        have hc1 : Continuous (fun p : R3 × R3 =>
            Real.fourierChar ⟪x, p.1⟫_ℝ • (m n p.1 * (Real.fourierChar (-⟪p.2, p.1⟫_ℝ) : ℂ))) := by
          have hc_f1 : Continuous (fun p : R3 × R3 => Real.fourierChar ⟪x, p.1⟫_ℝ) :=
            Real.continuous_fourierChar.comp (continuous_const.inner continuous_fst)
          have hc_f2 : Continuous (fun p : R3 × R3 => (Real.fourierChar (-⟪p.2, p.1⟫_ℝ) : ℂ)) :=
            continuous_subtype_val.comp
              (Real.continuous_fourierChar.comp ((continuous_snd.inner continuous_fst).neg))
          exact hc_f1.smul (((hm_cont n).comp continuous_fst).mul hc_f2)
        have heq : (Function.uncurry fun ξ y : R3 =>
            Real.fourierChar ⟪x, ξ⟫_ℝ • (m n ξ * (Real.fourierChar (-⟪y, ξ⟫_ℝ) • f y))) =
            fun p : R3 × R3 => (Real.fourierChar ⟪x, p.1⟫_ℝ • (m n p.1 * (Real.fourierChar (-⟪p.2, p.1⟫_ℝ) : ℂ))) * f p.2 := by
          ext ⟨ξ, y⟩; simp [Function.uncurry, Circle.smul_def, mul_assoc]
        rw [heq]
        exact hc1.aestronglyMeasurable.mul (hf1.aestronglyMeasurable.comp_snd)
      have hdom : Integrable (Function.uncurry fun ξ y : R3 => ‖m n ξ‖ * ‖f y‖) (volume.prod volume) :=
        (hm_int n).norm.mul_prod hf1.norm
      refine hdom.mono' hm_meas (Eventually.of_forall fun ⟨ξ, y⟩ => ?_)
      simp [Function.uncurry, Circle.smul_def, norm_fourierChar_coe]
    have hfinv_eq : 𝓕⁻ (g n) x = ∫ y, 𝓕 (m n) (y - x) * f y := by
      rw [Real.fourierInv_eq]
      have hinner : ∀ ξ, Real.fourierChar ⟪ξ, x⟫_ℝ • g n ξ =
          ∫ y, Real.fourierChar ⟪x, ξ⟫_ℝ • (m n ξ * (Real.fourierChar (-⟪y, ξ⟫_ℝ) • f y)) := fun ξ => by
        dsimp only [g]
        rw [real_inner_comm ξ x, Real.fourier_eq, Circle.smul_def, smul_eq_mul,
          ← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [Circle.smul_def, smul_eq_mul]
      simp_rw [hinner]
      rw [integral_integral_swap hprod_int]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [Real.fourier_eq, ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp only [Circle.smul_def, smul_eq_mul]
      have hchar : (Real.fourierChar ⟪x, ξ⟫_ℝ : ℂ) * (Real.fourierChar (-⟪y, ξ⟫_ℝ) : ℂ) =
          (Real.fourierChar (-⟪ξ, y - x⟫_ℝ) : ℂ) := by
        rw [Real.fourierChar_apply, Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_add]
        congr 1
        rw [inner_sub_right, real_inner_comm ξ y, real_inner_comm ξ x]
        push_cast; ring
      calc (Real.fourierChar ⟪x, ξ⟫_ℝ : ℂ) * (m n ξ * ((Real.fourierChar (-⟪y, ξ⟫_ℝ) : ℂ) * f y))
          = ((Real.fourierChar ⟪x, ξ⟫_ℝ : ℂ) * (Real.fourierChar (-⟪y, ξ⟫_ℝ) : ℂ)) * m n ξ * f y := by ring
        _ = (Real.fourierChar (-⟪ξ, y - x⟫_ℝ) : ℂ) * m n ξ * f y := by rw [hchar]
    rw [hfinv_eq]
    have hker_bdd : ∀ w : R3, ‖𝓕 (m n) w‖ ≤ (4 * π * |t|) ^ (-(3 / 2 : ℝ)) := by
      intro w
      have hgf := fourier_gaussian_innerProductSpace (V := R3) (hb_re n) w
      have hdim : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
      rw [hdim] at hgf
      have hm_eq : 𝓕 (m n) w = ((π : ℂ) / b n) ^ ((3 : ℂ) / 2) *
          Complex.exp (-(π : ℂ) ^ 2 * ((‖w‖ ^ 2 : ℝ) : ℂ) / b n) := by
        simpa [m] using hgf
      rw [hm_eq, norm_mul]
      have hexp_le : ‖Complex.exp (-(π : ℂ) ^ 2 * ((‖w‖ ^ 2 : ℝ) : ℂ) / b n)‖ ≤ 1 := by
        rw [Complex.norm_exp]
        apply Real.exp_le_one_iff.mpr
        have hre : (-(π : ℂ) ^ 2 * ((‖w‖ ^ 2 : ℝ) : ℂ) / b n).re =
            -(π ^ 2 * ‖w‖ ^ 2 * (b n).re / Complex.normSq (b n)) := by
          have hnum_eq : -(π : ℂ) ^ 2 * ((‖w‖ ^ 2 : ℝ) : ℂ) = ((-(π ^ 2 * ‖w‖ ^ 2) : ℝ) : ℂ) := by
            push_cast; ring
          rw [div_eq_mul_inv, hnum_eq, Complex.re_ofReal_mul, Complex.inv_re]
          ring
        rw [hre]
        have hnsq : 0 ≤ Complex.normSq (b n) := Complex.normSq_nonneg _
        have hnum : 0 ≤ π ^ 2 * ‖w‖ ^ 2 * (b n).re := mul_nonneg (by positivity) (hb_re n).le
        linarith [div_nonneg hnum hnsq]
      have hpow_le : ‖((π : ℂ) / b n) ^ ((3 : ℂ) / 2)‖ ≤ (4 * π * |t|) ^ (-(3 / 2 : ℝ)) := by
        have hdiv_ne : (π : ℂ) / b n ≠ 0 := by
          apply div_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero)
          intro h0; have := hb_re n; rw [h0, Complex.zero_re] at this; exact lt_irrefl 0 this
        have hnorm_cpow : ‖((π : ℂ) / b n) ^ ((3 : ℂ) / 2)‖ = ‖(π : ℂ) / b n‖ ^ (3 / 2 : ℝ) := by
          rw [Complex.cpow_def_of_ne_zero hdiv_ne, Complex.norm_exp,
            Real.rpow_def_of_pos (norm_pos_iff.mpr hdiv_ne)]
          congr 1
          have h32 : ((3 : ℂ) / 2) = ((3 / 2 : ℝ) : ℂ) := by push_cast; rfl
          rw [h32, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
            Complex.log_re]
        rw [hnorm_cpow, norm_div, Complex.norm_real, Real.norm_of_nonneg pi_pos.le]
        have hle_base : π / ‖b n‖ ≤ (4 * π * |t|)⁻¹ := by
          have h4t : 0 < 4 * π * |t| := by positivity
          have hbn_pos : 0 < ‖b n‖ := lt_of_lt_of_le (by positivity) (hb_norm_ge n)
          rw [div_le_iff₀ hbn_pos, inv_mul_eq_div, le_div_iff₀ h4t]
          have := hb_norm_ge n
          nlinarith [pi_pos, abs_pos.mpr ht]
        rw [rpow_neg (by positivity), ← inv_rpow (by positivity)]
        exact rpow_le_rpow (by positivity) hle_base (by norm_num)
      exact (mul_le_of_le_one_right (norm_nonneg _) hexp_le).trans hpow_le
    calc ‖∫ y, 𝓕 (m n) (y - x) * f y‖
        ≤ ∫ y, ‖𝓕 (m n) (y - x) * f y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, (4 * π * |t|) ^ (-(3 / 2 : ℝ)) * ‖f y‖ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (hf1.norm.const_mul _) (Eventually.of_forall fun y => ?_)
          dsimp only; rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hker_bdd (y - x)) (norm_nonneg _)
      _ = (4 * π * |t|) ^ (-(3 / 2 : ℝ)) * ∫ y, ‖f y‖ := integral_const_mul _ _
  -- Show g n → schrodMult t * 𝓕 f in L² as n → ∞, hence 𝓕⁻ (g n) → schrodFun t f in L²
  have hL2_tendsto : Tendsto (fun n : ℕ =>
      (Lp.fourierTransformₗᵢ R3 ℂ).symm ((hg2 n).toLp (g n))) atTop
      (𝓝 (schrodL2 t (hf2.toLp f))) := by
    have hmult_eq : schrodL2 t (hf2.toLp f) =
        (Lp.fourierTransformₗᵢ R3 ℂ).symm (schrodMultL2 t (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f))) := rfl
    rw [hmult_eq]
    refine ((Lp.fourierTransformₗᵢ R3 ℂ).symm.continuous.tendsto _).comp ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_sq : ∀ n : ℕ,
        ‖(hg2 n).toLp (g n) - schrodMultL2 t (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f))‖ ^ 2 =
        ∫ ξ, ‖(m n ξ - schrodMult t ξ) * 𝓕 f ξ‖ ^ 2 := fun n => by
      have hsub_ae : (((hg2 n).toLp (g n) - schrodMultL2 t (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f)) : L2R3) : R3 → ℂ) =ᵐ[volume]
          fun ξ => (m n ξ - schrodMult t ξ) * 𝓕 f ξ := by
        filter_upwards [Lp.coeFn_sub ((hg2 n).toLp (g n)) _, (hg2 n).coeFn_toLp,
          schrodMultL2_coeFn t _, hFf_eq] with ξ h1 h2 h3 h4
        rw [h1, Pi.sub_apply, h2, h3, h4]; dsimp only [g]; ring
      have hmem_sub := (Lp.memLp ((hg2 n).toLp (g n) - schrodMultL2 t (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f)))).ae_eq hsub_ae
      have hsq_eq : ‖(hg2 n).toLp (g n) - schrodMultL2 t (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f))‖ ^ 2 =
          (∫⁻ ξ, ENNReal.ofReal (‖(m n ξ - schrodMult t ξ) * 𝓕 f ξ‖ ^ 2)).toReal := by
        have h2 : eLpNorm (((hg2 n).toLp (g n) - schrodMultL2 t (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f)) : L2R3) : R3 → ℂ) 2 volume =
            (∫⁻ ξ, ENNReal.ofReal (‖(m n ξ - schrodMult t ξ) * 𝓕 f ξ‖ ^ 2)) ^ (1 / 2 : ℝ) := by
          rw [eLpNorm_congr_ae hsub_ae, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
          simp only [ENNReal.toReal_ofNat]
          congr 1
          refine lintegral_congr fun ξ => ?_
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
            rpow_two]
        rw [Lp.norm_def, ← ENNReal.toReal_pow, h2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
      rw [hsq_eq]
      have hint_sq : Integrable (fun ξ => ‖(m n ξ - schrodMult t ξ) * 𝓕 f ξ‖ ^ 2) volume :=
        hmem_sub.norm.integrable_sq
      rw [← ofReal_integral_eq_lintegral_ofReal hint_sq (Eventually.of_forall fun _ => sq_nonneg _),
        ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
    have hsq_tendsto : Tendsto (fun n : ℕ => ∫ ξ, ‖(m n ξ - schrodMult t ξ) * 𝓕 f ξ‖ ^ 2) atTop (𝓝 0) := by
      have hdom : Integrable (fun ξ => 4 * ‖𝓕 f ξ‖ ^ 2) volume := hFf_L2.norm.integrable_sq.const_mul 4
      have h0 : (0 : ℝ) = ∫ _ξ : R3, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun ξ => 4 * ‖𝓕 f ξ‖ ^ 2) ?_ hdom ?_ ?_
      · intro n
        exact (((hm_cont n).sub (continuous_schrodMult t)).mul hFf_cont).norm.pow 2 |>.aestronglyMeasurable
      · intro n
        exact Eventually.of_forall fun ξ => by
          rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
          have hle : ‖m n ξ - schrodMult t ξ‖ ≤ 2 := by
            calc ‖m n ξ - schrodMult t ξ‖ ≤ ‖m n ξ‖ + ‖schrodMult t ξ‖ := norm_sub_le _ _
              _ ≤ 1 + 1 := add_le_add (hm_norm_le n ξ) (norm_schrodMult t ξ).le
              _ = 2 := by norm_num
          have hsq : ‖m n ξ - schrodMult t ξ‖ ^ 2 ≤ 4 := by
            nlinarith [norm_nonneg (m n ξ - schrodMult t ξ)]
          exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      · refine Eventually.of_forall fun ξ => ?_
        have hm_lim : Tendsto (fun n : ℕ => m n ξ) atTop (𝓝 (schrodMult t ξ)) := by
          have hexp_lim : Tendsto (fun n : ℕ => -(b n) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) atTop
              (𝓝 ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I)) := by
            have h1n : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat
            have h1n_c : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) :=
              (Complex.continuous_ofReal.tendsto 0).comp h1n
            have hb_lim : Tendsto b atTop (𝓝 (((4 * π ^ 2 : ℝ) : ℂ) * ((0 : ℂ) + (t : ℂ) * Complex.I))) :=
              tendsto_const_nhds.mul (h1n_c.add tendsto_const_nhds)
            have hmul := (hb_lim.neg).mul_const ((‖ξ‖ ^ 2 : ℝ) : ℂ)
            convert hmul using 2
            push_cast; ring
          exact (Complex.continuous_exp.tendsto _).comp hexp_lim
        have hsub_lim : Tendsto (fun n : ℕ => ‖(m n ξ - schrodMult t ξ) * 𝓕 f ξ‖ ^ 2) atTop (𝓝 0) := by
          have h1 := ((hm_lim.sub (tendsto_const_nhds (x := schrodMult t ξ))).mul_const (𝓕 f ξ)).norm.pow 2
          simpa using h1
        exact hsub_lim
    -- From ‖a_n‖² → 0 deduce ‖a_n‖ → 0
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun n => ?_
    dsimp only [Function.comp_apply]
    rw [← hnorm_sq n, Real.sqrt_sq (norm_nonneg _)]
  -- Extract a.e. convergent subsequence in L²
  have hsubseq : TendstoInMeasure volume
      (fun n : ℕ => (((Lp.fourierTransformₗᵢ R3 ℂ).symm ((hg2 n).toLp (g n)) : L2R3) : R3 → ℂ))
      atTop ((schrodL2 t (hf2.toLp f) : L2R3) : R3 → ℂ) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p := 2) (by norm_num) (by norm_num)
      (fun n => Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp hL2_tendsto)
    have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
    rw [ENNReal.ofReal_zero] at h2
    refine h2.congr fun n => ?_
    dsimp only [Function.comp_apply]
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    exact eLpNorm_congr_ae (Lp.coeFn_sub _ _)
  obtain ⟨φ, _hφ_mono, hφ_ae⟩ := hsubseq.exists_seq_tendsto_ae
  rw [schrodFun_of_memLp t hf2]
  have hfinv_all : ∀ᵐ x, ∀ n : ℕ,
      (((Lp.fourierTransformₗᵢ R3 ℂ).symm ((hg2 (φ n)).toLp (g (φ n))) : L2R3) : R3 → ℂ) x =
      𝓕⁻ (g (φ n)) x :=
    ae_all_iff.mpr fun n => fourierInvL2_eq_ae_fourierInv (hg1 (φ n)) (hg2 (φ n))
  filter_upwards [hφ_ae, hfinv_all] with x hx_lim hx_eq
  have hnorm_lim : Tendsto (fun n => ‖𝓕⁻ (g (φ n)) x‖) atTop (𝓝 ‖(schrodL2 t (hf2.toLp f) : R3 → ℂ) x‖) := by
    refine hx_lim.norm.congr fun n => ?_
    rw [hx_eq n]
  exact le_of_tendsto' hnorm_lim fun n => hpoint_bdd (φ n) x

end SchrodingerPropagator

section L2LrNormMin
open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology
lemma continuous_schrodL2_apply (f : L2R3) : Continuous (fun t : ℝ => schrodL2 t f) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  set g : L2R3 := Lp.fourierTransformₗᵢ R3 ℂ f
  have hnorm_sq : ∀ t : ℝ, ‖schrodL2 t f - schrodL2 t₀ f‖ ^ 2 =
      ∫ ξ, ‖(schrodMult t ξ - schrodMult t₀ ξ) * (g : R3 → ℂ) ξ‖ ^ 2 := fun t => by
    have h1 : ‖schrodL2 t f - schrodL2 t₀ f‖ = ‖schrodMultL2 t g - schrodMultL2 t₀ g‖ := by
      have hsub : schrodL2 t f - schrodL2 t₀ f =
          (Lp.fourierTransformₗᵢ R3 ℂ).symm (schrodMultL2 t g - schrodMultL2 t₀ g) := by
        rw [map_sub]; rfl
      rw [hsub, (Lp.fourierTransformₗᵢ R3 ℂ).symm.norm_map]
    rw [h1]
    have hsub_ae : ((schrodMultL2 t g - schrodMultL2 t₀ g : L2R3) : R3 → ℂ) =ᵐ[volume]
        fun ξ => (schrodMult t ξ - schrodMult t₀ ξ) * (g : R3 → ℂ) ξ := by
      filter_upwards [Lp.coeFn_sub (schrodMultL2 t g) (schrodMultL2 t₀ g),
        schrodMultL2_coeFn t g, schrodMultL2_coeFn t₀ g] with ξ h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]; ring
    have hmem := (Lp.memLp (schrodMultL2 t g - schrodMultL2 t₀ g)).ae_eq hsub_ae
    have h2 : eLpNorm ((schrodMultL2 t g - schrodMultL2 t₀ g : L2R3) : R3 → ℂ) 2 volume =
        (∫⁻ ξ, ENNReal.ofReal (‖(schrodMult t ξ - schrodMult t₀ ξ) * (g : R3 → ℂ) ξ‖ ^ 2)) ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_congr_ae hsub_ae, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_ofNat]
      congr 1
      refine lintegral_congr fun ξ => ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), rpow_two]
    have hsq : ‖schrodMultL2 t g - schrodMultL2 t₀ g‖ ^ 2 =
        (∫⁻ ξ, ENNReal.ofReal (‖(schrodMult t ξ - schrodMult t₀ ξ) * (g : R3 → ℂ) ξ‖ ^ 2)).toReal := by
      rw [Lp.norm_def, ← ENNReal.toReal_pow, h2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rw [hsq, ← ofReal_integral_eq_lintegral_ofReal hmem.norm.integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
  have hsq_lim : Tendsto (fun t : ℝ => ∫ ξ, ‖(schrodMult t ξ - schrodMult t₀ ξ) * (g : R3 → ℂ) ξ‖ ^ 2)
      (𝓝 t₀) (𝓝 0) := by
    have hdom : Integrable (fun ξ => 4 * ‖(g : R3 → ℂ) ξ‖ ^ 2) volume :=
      (Lp.memLp g).norm.integrable_sq.const_mul 4
    have h0 : (0 : ℝ) = ∫ _ξ : R3, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence (fun ξ => 4 * ‖(g : R3 → ℂ) ξ‖ ^ 2)
      ?_ ?_ hdom ?_
    · exact Eventually.of_forall fun t =>
        (((continuous_schrodMult t).sub (continuous_schrodMult t₀)).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable g)).norm.pow 2
    · exact Eventually.of_forall fun t => Eventually.of_forall fun ξ => by
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
        have hle : ‖schrodMult t ξ - schrodMult t₀ ξ‖ ≤ 2 := by
          calc ‖schrodMult t ξ - schrodMult t₀ ξ‖ ≤ ‖schrodMult t ξ‖ + ‖schrodMult t₀ ξ‖ := norm_sub_le _ _
            _ = 2 := by rw [norm_schrodMult, norm_schrodMult]; norm_num
        have hsq : ‖schrodMult t ξ - schrodMult t₀ ξ‖ ^ 2 ≤ 4 := by
          nlinarith [norm_nonneg (schrodMult t ξ - schrodMult t₀ ξ)]
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    · refine Eventually.of_forall fun ξ => ?_
      have hc : Continuous (fun t : ℝ => schrodMult t ξ) := by
        unfold schrodMult
        exact Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp
            (((continuous_const.mul continuous_id).mul continuous_const).neg)).mul continuous_const)
      have h1 := (((hc.tendsto t₀).sub (tendsto_const_nhds (x := schrodMult t₀ ξ))).mul_const
        ((g : R3 → ℂ) ξ)).norm.pow 2
      simpa using h1
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun t => ?_
  dsimp only [Function.comp_apply]
  rw [← hnorm_sq t, Real.sqrt_sq (norm_nonneg _)]

lemma continuous_schrodL2_uncurry : Continuous (fun p : ℝ × L2R3 => schrodL2 p.1 p.2) := by
  rw [Metric.continuous_iff]
  intro ⟨t₀, f₀⟩ ε hε
  have hc := Metric.continuous_iff.mp (continuous_schrodL2_apply f₀) t₀ (ε / 2) (by linarith)
  obtain ⟨δ, hδ, hδ_spec⟩ := hc
  refine ⟨min δ (ε / 2), lt_min hδ (by linarith), fun ⟨t, f⟩ hdist => ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have h1 : dist (schrodL2 t f) (schrodL2 t f₀) < ε / 2 := by
    rw [dist_eq_norm, ← map_sub, (schrodL2 t).norm_map, ← dist_eq_norm]
    exact hdist.2.trans_le (min_le_right _ _)
  have h2 : dist (schrodL2 t f₀) (schrodL2 t₀ f₀) < ε / 2 :=
    hδ_spec t (hdist.1.trans_le (min_le_left _ _))
  exact (dist_triangle _ (schrodL2 t f₀) _).trans_lt (by linarith)

lemma aestronglyMeasurable_schrodL2_comp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {t : X → ℝ} {F : X → L2R3}
    (ht : AEStronglyMeasurable t μ) (hF : AEStronglyMeasurable F μ) :
    AEStronglyMeasurable (fun x => schrodL2 (t x) (F x)) μ := by
  let t₀ := ht.mk t
  let F₀ := hF.mk F
  have ht₀ := ht.stronglyMeasurable_mk
  have hF₀ := hF.stronglyMeasurable_mk
  refine ⟨fun x => schrodL2 (t₀ x) (F₀ x), ?_, ?_⟩
  · refine stronglyMeasurable_of_tendsto atTop
      (f := fun n x => schrodL2 (ht₀.approx n x) (hF₀.approx n x))
      (fun n => ((ht₀.approx n).pair (hF₀.approx n) |>.map
        (fun p : ℝ × L2R3 => schrodL2 p.1 p.2)).stronglyMeasurable) ?_
    rw [tendsto_pi_nhds]
    intro x
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h1 := Metric.tendsto_atTop.mp (hF₀.tendsto_approx x) (ε / 2) (by linarith)
    have h2 := Metric.tendsto_atTop.mp
      (((continuous_schrodL2_apply (F₀ x)).tendsto (t₀ x)).comp (ht₀.tendsto_approx x))
      (ε / 2) (by linarith)
    obtain ⟨N₁, hN₁⟩ := h1
    obtain ⟨N₂, hN₂⟩ := h2
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have ha : dist (schrodL2 (ht₀.approx n x) (hF₀.approx n x)) (schrodL2 (ht₀.approx n x) (F₀ x)) < ε / 2 := by
      rw [dist_eq_norm, ← map_sub, (schrodL2 _).norm_map, ← dist_eq_norm]
      exact hN₁ n (le_trans (le_max_left _ _) hn)
    have hb : dist (schrodL2 (ht₀.approx n x) (F₀ x)) (schrodL2 (t₀ x) (F₀ x)) < ε / 2 :=
      hN₂ n (le_trans (le_max_right _ _) hn)
    exact (dist_triangle _ _ _).trans_lt (by linarith)
  · filter_upwards [ht.ae_eq_mk, hF.ae_eq_mk] with x h1 h2
    rw [h1, h2]

lemma aestronglyMeasurable_schrodL2_neg {F : ℝ → L2R3} {μ : Measure ℝ}
    (hF : AEStronglyMeasurable F μ) :
    AEStronglyMeasurable (fun s => schrodL2 (-s) (F s)) μ :=
  aestronglyMeasurable_schrodL2_comp continuous_neg.aestronglyMeasurable hF

lemma integrableOn_schrodL2_neg {F : ℝ → L2R3} {E : Set ℝ}
    (hF : IntegrableOn F E volume) :
    IntegrableOn (fun s => schrodL2 (-s) (F s)) E volume :=
  hF.norm.mono' (aestronglyMeasurable_schrodL2_neg hF.aestronglyMeasurable)
    (Eventually.of_forall fun s => by rw [(schrodL2 (-s)).norm_map])

/-- The `r`-th power of the `L^r(ℝ³)` norm of an element of `L²(ℝ³)`. -/
noncomputable def L2LrPow (r : ℝ) (v : L2R3) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (‖(v : R3 → ℂ) x‖ ^ r)

/-- The `L^r(ℝ³)` norm (in `ℝ≥0∞`) of an element of `L²(ℝ³)`. -/
noncomputable def L2LrNorm (r : ℝ) (v : L2R3) : ℝ≥0∞ :=
  (L2LrPow r v) ^ (1 / r)

lemma L2LrPow_eq_of_ae_eq {r : ℝ} {v : L2R3} {f : R3 → ℂ} (h : (v : R3 → ℂ) =ᵐ[volume] f) :
    L2LrPow r v = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ r) := by
  unfold L2LrPow
  refine lintegral_congr_ae ?_
  filter_upwards [h] with x hx; rw [hx]

lemma L2LrNorm_eq_of_ae_eq {r : ℝ} {v : L2R3} {f : R3 → ℂ} (h : (v : R3 → ℂ) =ᵐ[volume] f) :
    L2LrNorm r v = (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ r)) ^ (1 / r) := by
  unfold L2LrNorm; rw [L2LrPow_eq_of_ae_eq h]

lemma L2LrPow_zero {r : ℝ} (hr : 0 < r) : L2LrPow r 0 = 0 := by
  rw [L2LrPow_eq_of_ae_eq (Lp.coeFn_zero ℂ 2 volume)]
  simp [Real.zero_rpow hr.ne']

lemma L2LrNorm_zero {r : ℝ} (hr : 0 < r) : L2LrNorm r 0 = 0 := by
  unfold L2LrNorm; rw [L2LrPow_zero hr, ENNReal.zero_rpow_of_pos (by positivity)]

lemma L2LrPow_eq_zero_iff {r : ℝ} (hr : 0 < r) (v : L2R3) : L2LrPow r v = 0 ↔ v = 0 := by
  constructor
  · intro h0
    have hm : AEMeasurable (fun x => ENNReal.ofReal (‖(v : R3 → ℂ) x‖ ^ r)) volume :=
      (((Lp.aestronglyMeasurable v).norm.aemeasurable).pow_const r).ennreal_ofReal
    have hae := (lintegral_eq_zero_iff' hm).mp h0
    apply Lp.ext
    filter_upwards [hae, Lp.coeFn_zero ℂ 2 volume] with x hx hz
    rw [hz, Pi.zero_apply]
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hx
    by_contra hne
    have hpos : 0 < ‖(v : R3 → ℂ) x‖ := norm_pos_iff.mpr hne
    exact not_lt.mpr hx (rpow_pos_of_pos hpos r)
  · intro h0; rw [h0, L2LrPow_zero hr]

lemma L2LrNorm_eq_zero_iff {r : ℝ} (hr : 0 < r) (v : L2R3) : L2LrNorm r v = 0 ↔ v = 0 := by
  unfold L2LrNorm
  rw [ENNReal.rpow_eq_zero_iff]
  constructor
  · rintro (⟨h0, _⟩ | ⟨_, hneg⟩)
    · exact (L2LrPow_eq_zero_iff hr v).mp h0
    · linarith [show (0 : ℝ) < 1 / r by positivity]
  · intro h0; left; exact ⟨(L2LrPow_eq_zero_iff hr v).mpr h0, by positivity⟩

lemma L2LrNorm_smul {r : ℝ} (hr : 0 < r) (c : ℂ) (v : L2R3) :
    L2LrNorm r (c • v) = ENNReal.ofReal ‖c‖ * L2LrNorm r v := by
  unfold L2LrNorm
  rw [L2LrPow_eq_of_ae_eq (Lp.coeFn_smul c v)]
  have h1 : ∀ x, ENNReal.ofReal (‖(c • (v : R3 → ℂ)) x‖ ^ r) =
      ENNReal.ofReal (‖c‖ ^ r) * ENNReal.ofReal (‖(v : R3 → ℂ) x‖ ^ r) := fun x => by
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_rpow (norm_nonneg _) (norm_nonneg _),
      ENNReal.ofReal_mul (rpow_nonneg (norm_nonneg _) _)]
  simp_rw [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (rpow_nonneg (norm_nonneg _) _) (by positivity),
    ← rpow_mul (norm_nonneg _), mul_one_div_cancel hr.ne', rpow_one]
  rfl

lemma L2LrNorm_add_le {r : ℝ} (hr : 1 ≤ r) (v₁ v₂ : L2R3) :
    L2LrNorm r (v₁ + v₂) ≤ L2LrNorm r v₁ + L2LrNorm r v₂ := by
  have hr_pos : 0 < r := by linarith
  have h1 : L2LrNorm r (v₁ + v₂) ≤
      (∫⁻ x, (ENNReal.ofReal ‖(v₁ : R3 → ℂ) x‖ + ENNReal.ofReal ‖(v₂ : R3 → ℂ) x‖) ^ r) ^ (1 / r) := by
    unfold L2LrNorm
    rw [L2LrPow_eq_of_ae_eq (Lp.coeFn_add v₁ v₂)]
    refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (by positivity)
    rw [Pi.add_apply, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hr_pos.le]
    exact ENNReal.ofReal_le_ofReal (rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hr_pos.le)
  have h2 := ENNReal.lintegral_Lp_add_le
    ((Lp.aestronglyMeasurable v₁).norm.aemeasurable.ennreal_ofReal)
    ((Lp.aestronglyMeasurable v₂).norm.aemeasurable.ennreal_ofReal) hr
  have hrewrite : ∀ v : L2R3,
      (∫⁻ x, (ENNReal.ofReal ‖(v : R3 → ℂ) x‖) ^ r) ^ (1 / r) = L2LrNorm r v := fun v => by
    unfold L2LrNorm L2LrPow
    congr 1
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr_pos.le]
  rw [hrewrite v₁, hrewrite v₂] at h2
  exact h1.trans h2

lemma L2LrNorm_finset_sum_le {r : ℝ} (hr : 1 ≤ r) {ι : Type*} (s : Finset ι) (v : ι → L2R3) :
    L2LrNorm r (∑ i ∈ s, v i) ≤ ∑ i ∈ s, L2LrNorm r (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [L2LrNorm_zero (by linarith : 0 < r)]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (L2LrNorm_add_le hr _ _).trans (add_le_add le_rfl ih)

/-- Lower semicontinuity of `L2LrPow r` on `L2R3` via Fatou on an a.e.-convergent subsequence. -/
lemma L2LrPow_le_liminf {r : ℝ} (hr : 0 < r) {v : ℕ → L2R3} {w : L2R3}
    (hlim : Tendsto v atTop (𝓝 w)) :
    L2LrPow r w ≤ atTop.liminf (fun n => L2LrPow r (v n)) := by
  by_cases htop : atTop.liminf (fun n => L2LrPow r (v n)) = ⊤
  · rw [htop]; exact le_top
  obtain ⟨φ, hφ_lim, hφ_atTop⟩ := exists_seq_tendsto_liminf (f := atTop) (u := fun n => L2LrPow r (v n))
  have hvφ : Tendsto (v ∘ φ) atTop (𝓝 w) := hlim.comp hφ_atTop
  have hmeas : TendstoInMeasure volume (fun n => ((v (φ n) : L2R3) : R3 → ℂ)) atTop ((w : R3 → ℂ)) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p := 2) (by norm_num) (by norm_num)
      (fun n => Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    have h1 := tendsto_iff_norm_sub_tendsto_zero.mp hvφ
    have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
    rw [ENNReal.ofReal_zero] at h2
    refine h2.congr fun n => ?_
    dsimp only [Function.comp_apply]
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    exact eLpNorm_congr_ae (Lp.coeFn_sub _ _)
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ := hmeas.exists_seq_tendsto_ae
  have hfatou : L2LrPow r w ≤ atTop.liminf (fun n => L2LrPow r (v (φ (ψ n)))) := by
    unfold L2LrPow
    have hpt : (fun x => ENNReal.ofReal (‖(w : R3 → ℂ) x‖ ^ r)) =ᵐ[volume]
        fun x => atTop.liminf (fun n => ENNReal.ofReal (‖(v (φ (ψ n)) : R3 → ℂ) x‖ ^ r)) := by
      filter_upwards [hψ_ae] with x hx
      have hc : Continuous (fun z : ℂ => ENNReal.ofReal (‖z‖ ^ r)) :=
        ENNReal.continuous_ofReal.comp (continuous_norm.rpow_const fun _ => Or.inr hr.le)
      exact ((hc.tendsto _).comp hx).liminf_eq.symm
    rw [lintegral_congr_ae hpt]
    exact lintegral_liminf_le' fun n =>
      (((Lp.aestronglyMeasurable _).norm.aemeasurable).pow_const r).ennreal_ofReal
  have hsub_lim : atTop.liminf (fun n => L2LrPow r (v (φ (ψ n)))) =
      atTop.liminf (fun n => L2LrPow r (v n)) :=
    (hφ_lim.comp hψ_mono.tendsto_atTop).liminf_eq
  rw [hsub_lim] at hfatou
  exact hfatou

lemma L2LrNorm_le_liminf {r : ℝ} (hr : 0 < r) {v : ℕ → L2R3} {w : L2R3}
    (hlim : Tendsto v atTop (𝓝 w)) :
    L2LrNorm r w ≤ atTop.liminf (fun n => L2LrNorm r (v n)) := by
  have hpow := L2LrPow_le_liminf hr hlim
  have hmono := ENNReal.rpow_le_rpow hpow (by positivity : 0 ≤ 1 / r)
  refine hmono.trans_eq ?_
  have hc : Continuous (fun x : ℝ≥0∞ => x ^ (1 / r)) := ENNReal.continuous_rpow_const
  exact (Monotone.map_liminf_of_continuousAt (f := fun x : ℝ≥0∞ => x ^ (1 / r))
    (fun a b hab => ENNReal.rpow_le_rpow hab (by positivity))
    (fun n => L2LrPow r (v n)) hc.continuousAt)

lemma isClosed_L2LrPow_le {r : ℝ} (hr : 0 < r) (c : ℝ≥0∞) :
    IsClosed {v : L2R3 | L2LrPow r v ≤ c} := by
  rw [← isSeqClosed_iff_isClosed]
  intro v w hv hlim
  exact (L2LrPow_le_liminf hr hlim).trans (Filter.liminf_le_of_frequently_le' (Eventually.of_forall hv).frequently)

lemma measurable_L2LrNorm_comp {r : ℝ} (hr : 0 < r) {X : Type*} [MeasurableSpace X]
    {f : X → L2R3} (hf : StronglyMeasurable f) :
    Measurable (fun x => L2LrNorm r (f x)) := by
  let _ : MeasurableSpace L2R3 := borel L2R3
  have _ : BorelSpace L2R3 := ⟨rfl⟩
  have hm_pow : Measurable (L2LrPow r) := by
    refine measurable_of_Ioi fun c => ?_
    have hopen : IsOpen (L2LrPow r ⁻¹' Ioi c) := by
      have heq : L2LrPow r ⁻¹' Ioi c = {v : L2R3 | L2LrPow r v ≤ c}ᶜ := by
        ext v; simp [Set.mem_Ioi, not_le]
      rw [heq]
      exact (isClosed_L2LrPow_le hr c).isOpen_compl
    exact hopen.measurableSet
  exact (hm_pow.pow_const (1 / r)).comp hf.measurable

end L2LrNormMin

section WeakDuhMin
open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace
open scoped ENNReal ContDiff InnerProductSpace RealInnerProductSpace Laplacian Topology
noncomputable def schrodSchwartz (ψ : SchwartzMap R3 ℂ) (τ : ℝ) (x : R3) : ℂ :=
  ∫ ξ, Real.fourierChar ⟪ξ, x⟫_ℝ • (schrodMult τ ξ * ((𝓕 ψ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ)

noncomputable def schrodSchwartzD1 (ψ : SchwartzMap R3 ℂ) (j : Fin 3) (τ : ℝ) (x : R3) : ℂ :=
  ∫ ξ, Real.fourierChar ⟪ξ, x⟫_ℝ •
    (((2 * π * ξ j : ℝ) : ℂ) * Complex.I * schrodMult τ ξ * ((𝓕 ψ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ)

noncomputable def schrodSchwartzD2 (ψ : SchwartzMap R3 ℂ) (j : Fin 3) (τ : ℝ) (x : R3) : ℂ :=
  ∫ ξ, Real.fourierChar ⟪ξ, x⟫_ℝ •
    (((-(4 * π ^ 2 * (ξ j) ^ 2) : ℝ) : ℂ) * schrodMult τ ξ * ((𝓕 ψ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ)

noncomputable def schrodSchwartzDt (ψ : SchwartzMap R3 ℂ) (τ : ℝ) (x : R3) : ℂ :=
  ∫ ξ, Real.fourierChar ⟪ξ, x⟫_ℝ •
    (((-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I * schrodMult τ ξ * ((𝓕 ψ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ)

lemma contDiff_schrodSchwartz (ψ : SchwartzMap R3 ℂ) (τ : ℝ) :
    ContDiff ℝ 2 (schrodSchwartz ψ τ) := by
  let Fψ : SchwartzMap R3 ℂ := 𝓕 ψ
  have h1 := VectorFourier.contDiff_fourierIntegral (V := R3) (W := R3) (E := ℂ) (N := 2)
    (μ := volume) (-innerSL ℝ) (f := fun ξ => schrodMult τ ξ * (Fψ : R3 → ℂ) ξ) (fun n _ => by
      have hdom : Integrable (fun ξ : R3 => ‖ξ‖ ^ n * ‖(Fψ : R3 → ℂ) ξ‖) volume :=
        Fψ.integrable_pow_mul volume n
      refine hdom.congr (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [norm_mul, norm_schrodMult, one_mul])
  have heq : VectorFourier.fourierIntegral Real.fourierChar volume (-innerSL ℝ).toLinearMap₁₂
      (fun ξ => schrodMult τ ξ * (Fψ : R3 → ℂ) ξ) = schrodSchwartz ψ τ := by
    ext x
    unfold VectorFourier.fourierIntegral schrodSchwartz
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp [Fψ]
  rwa [heq] at h1

lemma schrodSchwartz_ae_eq (ψ : SchwartzMap R3 ℂ) (τ : ℝ) :
    (schrodL2 τ (ψ.toLp 2 volume) : R3 → ℂ) =ᵐ[volume] schrodSchwartz ψ τ := by
  let Fψ : SchwartzMap R3 ℂ := 𝓕 ψ
  have h1 : schrodL2 τ (ψ.toLp 2 volume) =
      (Lp.fourierTransformₗᵢ R3 ℂ).symm (schrodMultL2 τ (Fψ.toLp 2 volume)) := by
    show (Lp.fourierTransformₗᵢ R3 ℂ).symm (schrodMultL2 τ (Lp.fourierTransformₗᵢ R3 ℂ (ψ.toLp 2 volume))) = _
    congr 2
    exact SchwartzMap.toLp_fourier_eq ψ
  have hg1 : Integrable (fun ξ => schrodMult τ ξ * (Fψ : R3 → ℂ) ξ) volume := by
    refine Fψ.integrable.norm.mono'
      ((measurable_schrodMult τ).aestronglyMeasurable.mul Fψ.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun ξ => by rw [norm_mul, norm_schrodMult, one_mul])
  have hg2 : MemLp (fun ξ => schrodMult τ ξ * (Fψ : R3 → ℂ) ξ) 2 volume := by
    refine (Fψ.memLp 2 volume).mono
      ((measurable_schrodMult τ).aestronglyMeasurable.mul Fψ.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun ξ => by rw [norm_mul, norm_schrodMult, one_mul])
  have heq_lp : schrodMultL2 τ (Fψ.toLp 2 volume) =
      hg2.toLp (fun ξ => schrodMult τ ξ * (Fψ : R3 → ℂ) ξ) := by
    apply Lp.ext
    filter_upwards [schrodMultL2_coeFn τ (Fψ.toLp 2 volume), SchwartzMap.coeFn_toLp Fψ 2 volume,
      hg2.coeFn_toLp] with ξ ha hb hc
    rw [ha, hb, hc]
  rw [h1, heq_lp]
  refine (fourierInvL2_eq_ae_fourierInv hg1 hg2).trans (Eventually.of_forall fun x => ?_)
  exact Real.fourierInv_eq _ _

lemma continuous_schrodSchwartz (ψ : SchwartzMap R3 ℂ) :
    Continuous (Function.uncurry (schrodSchwartz ψ)) := by
  let Fψ : SchwartzMap R3 ℂ := 𝓕 ψ
  refine continuous_of_dominated (bound := fun ξ => ‖(Fψ : R3 → ℂ) ξ‖) ?_ ?_ Fψ.integrable.norm ?_
  · intro ⟨τ, x⟩
    exact ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
      ((continuous_schrodMult τ).mul Fψ.continuous)).aestronglyMeasurable
  · intro ⟨τ, x⟩
    exact Eventually.of_forall fun ξ => by
      simp [Fψ, Circle.smul_def, norm_fourierChar_coe, norm_schrodMult]
  · refine Eventually.of_forall fun ξ => ?_
    have hc_mult : Continuous (fun τ : ℝ => schrodMult τ ξ) := by
      unfold schrodMult
      exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (((continuous_const.mul continuous_id).mul continuous_const).neg)).mul continuous_const)
    exact (Real.continuous_fourierChar.comp (continuous_const.inner continuous_snd)).smul
      ((hc_mult.comp continuous_fst).mul continuous_const)

lemma continuous_schrodSchwartzD1 (ψ : SchwartzMap R3 ℂ) (j : Fin 3) :
    Continuous (Function.uncurry (schrodSchwartzD1 ψ j)) := by
  let Fψ : SchwartzMap R3 ℂ := 𝓕 ψ
  have hdom : Integrable (fun ξ : R3 => (2 * π) * (‖ξ‖ ^ 1 * ‖(Fψ : R3 → ℂ) ξ‖)) volume :=
    (Fψ.integrable_pow_mul volume 1).const_mul (2 * π)
  refine continuous_of_dominated (bound := fun ξ => (2 * π) * (‖ξ‖ ^ 1 * ‖(Fψ : R3 → ℂ) ξ‖)) ?_ ?_ hdom ?_
  · intro ⟨τ, x⟩
    have hcξ : Continuous (fun ξ : R3 => (((2 * π * ξ j : ℝ) : ℂ) * Complex.I)) :=
      (Complex.continuous_ofReal.comp (continuous_const.mul (PiLp.continuous_apply 2 _ j))).mul continuous_const
    exact ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
      ((hcξ.mul (continuous_schrodMult τ)).mul Fψ.continuous)).aestronglyMeasurable
  · intro ⟨τ, x⟩
    exact Eventually.of_forall fun ξ => by
      simp only [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, Complex.norm_I,
        norm_schrodMult, one_mul, mul_one, Complex.norm_real, Real.norm_eq_abs, pow_one]
      rw [abs_of_pos two_pos, abs_of_pos pi_pos]
      have hle : |ξ j| ≤ ‖ξ‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) ξ j
      calc 2 * π * |ξ j| * ‖((𝓕 ψ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ‖
          = (2 * π) * (|ξ j| * ‖(Fψ : R3 → ℂ) ξ‖) := by dsimp only [Fψ]; ring
        _ ≤ (2 * π) * (‖ξ‖ * ‖(Fψ : R3 → ℂ) ξ‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) (by positivity)
  · refine Eventually.of_forall fun ξ => ?_
    have hc_mult : Continuous (fun τ : ℝ => schrodMult τ ξ) := by
      unfold schrodMult
      exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (((continuous_const.mul continuous_id).mul continuous_const).neg)).mul continuous_const)
    exact (Real.continuous_fourierChar.comp (continuous_const.inner continuous_snd)).smul
      (((continuous_const.mul (hc_mult.comp continuous_fst))).mul continuous_const)

lemma continuous_schrodSchwartzDt (ψ : SchwartzMap R3 ℂ) :
    Continuous (Function.uncurry (schrodSchwartzDt ψ)) := by
  let Fψ : SchwartzMap R3 ℂ := 𝓕 ψ
  have hdom : Integrable (fun ξ : R3 => (4 * π ^ 2) * (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖)) volume :=
    (Fψ.integrable_pow_mul volume 2).const_mul (4 * π ^ 2)
  refine continuous_of_dominated (bound := fun ξ => (4 * π ^ 2) * (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖)) ?_ ?_ hdom ?_
  · intro ⟨τ, x⟩
    have hcξ : Continuous (fun ξ : R3 => (((-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I)) :=
      (Complex.continuous_ofReal.comp ((continuous_const.mul (continuous_norm.pow 2)).neg)).mul continuous_const
    exact ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
      ((hcξ.mul (continuous_schrodMult τ)).mul Fψ.continuous)).aestronglyMeasurable
  · intro ⟨τ, x⟩
    exact Eventually.of_forall fun ξ => by
      simp only [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, Complex.norm_I,
        norm_schrodMult, one_mul, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg]
      rw [abs_of_nonneg (by positivity), mul_assoc]
  · refine Eventually.of_forall fun ξ => ?_
    have hc_mult : Continuous (fun τ : ℝ => schrodMult τ ξ) := by
      unfold schrodMult
      exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (((continuous_const.mul continuous_id).mul continuous_const).neg)).mul continuous_const)
    exact (Real.continuous_fourierChar.comp (continuous_const.inner continuous_snd)).smul
      (((continuous_const.mul (hc_mult.comp continuous_fst))).mul continuous_const)

lemma hasDerivAt_schrodSchwartz_t (ψ : SchwartzMap R3 ℂ) (τ : ℝ) (x : R3) :
    HasDerivAt (fun s => schrodSchwartz ψ s x) (schrodSchwartzDt ψ τ x) τ := by
  let Fψ : SchwartzMap R3 ℂ := 𝓕 ψ
  have hdom : Integrable (fun ξ : R3 => (4 * π ^ 2) * (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖)) volume :=
    (Fψ.integrable_pow_mul volume 2).const_mul (4 * π ^ 2)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Set.univ) Filter.univ_mem
    (F := fun s ξ => Real.fourierChar ⟪ξ, x⟫_ℝ • (schrodMult s ξ * (Fψ : R3 → ℂ) ξ))
    (F' := fun s ξ => Real.fourierChar ⟪ξ, x⟫_ℝ •
      (((-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I * schrodMult s ξ * (Fψ : R3 → ℂ) ξ))
    (bound := fun ξ => (4 * π ^ 2) * (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖))
    (Eventually.of_forall fun s =>
      ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
        ((continuous_schrodMult s).mul Fψ.continuous)).aestronglyMeasurable)
    (Fψ.integrable.norm.mono'
      ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
        ((continuous_schrodMult τ).mul Fψ.continuous)).aestronglyMeasurable
      (Eventually.of_forall fun ξ => by simp [Circle.smul_def, norm_fourierChar_coe, norm_schrodMult]))
    (by
      have hcξ : Continuous (fun ξ : R3 => (((-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I)) :=
        (Complex.continuous_ofReal.comp ((continuous_const.mul (continuous_norm.pow 2)).neg)).mul continuous_const
      exact ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
        ((hcξ.mul (continuous_schrodMult τ)).mul Fψ.continuous)).aestronglyMeasurable)
    (Eventually.of_forall fun ξ s _ => by
      simp only [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, Complex.norm_I,
        norm_schrodMult, one_mul, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg]
      rw [abs_of_nonneg (by positivity), mul_assoc])
    hdom
    (Eventually.of_forall fun ξ s _ => by
      have harg : HasDerivAt (fun r : ℝ => ((-(4 * π ^ 2 * r * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I)
          (((-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I) s := by
        have h1 : HasDerivAt (fun r : ℝ => -(4 * π ^ 2 * r * ‖ξ‖ ^ 2)) (-(4 * π ^ 2 * ‖ξ‖ ^ 2)) s := by
          have h0 : HasDerivAt (fun r : ℝ => -(4 * π ^ 2 * ‖ξ‖ ^ 2) * r) (-(4 * π ^ 2 * ‖ξ‖ ^ 2)) s := by
            simpa using (hasDerivAt_id s).const_mul (-(4 * π ^ 2 * ‖ξ‖ ^ 2))
          have heq : (fun r : ℝ => -(4 * π ^ 2 * r * ‖ξ‖ ^ 2)) = fun r => -(4 * π ^ 2 * ‖ξ‖ ^ 2) * r := by
            ext r; ring
          rwa [heq]
        have h2 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1).mul_const Complex.I
        exact h2
      have hexp : HasDerivAt (fun r : ℝ => schrodMult r ξ)
          (schrodMult s ξ * (((-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I)) s :=
        harg.cexp
      have h2 := (hexp.mul_const ((Fψ : R3 → ℂ) ξ)).const_mul (Real.fourierChar ⟪ξ, x⟫_ℝ : ℂ)
      have hfun_eq : (fun r : ℝ => (Real.fourierChar ⟪ξ, x⟫_ℝ : ℂ) * (schrodMult r ξ * (Fψ : R3 → ℂ) ξ)) =
          (fun r : ℝ => Real.fourierChar ⟪ξ, x⟫_ℝ • (schrodMult r ξ * (Fψ : R3 → ℂ) ξ)) := by
        ext r; simp [Circle.smul_def]
      have hval_eq : (Real.fourierChar ⟪ξ, x⟫_ℝ : ℂ) *
          (schrodMult s ξ * (((-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I) * (Fψ : R3 → ℂ) ξ) =
          Real.fourierChar ⟪ξ, x⟫_ℝ •
            (((-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I * schrodMult s ξ * (Fψ : R3 → ℂ) ξ) := by
        simp only [Circle.smul_def, smul_eq_mul]; ring
      rw [← hfun_eq, ← hval_eq]
      exact h2)
  exact hres.2

lemma hasDerivAt_schrodSchwartz_coord (ψ : SchwartzMap R3 ℂ) (j : Fin 3) (τ : ℝ) (x : R3) :
    HasDerivAt (fun s : ℝ => schrodSchwartz ψ τ (x + s • EuclideanSpace.single j (1 : ℝ)))
      (schrodSchwartzD1 ψ j τ x) 0 := by
  let Fψ : SchwartzMap R3 ℂ := 𝓕 ψ
  have hdom : Integrable (fun ξ : R3 => (2 * π) * (‖ξ‖ ^ 1 * ‖(Fψ : R3 → ℂ) ξ‖)) volume :=
    (Fψ.integrable_pow_mul volume 1).const_mul (2 * π)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := (0 : ℝ))
    (s := Set.univ) Filter.univ_mem
    (F := fun s ξ => Real.fourierChar ⟪ξ, x + s • EuclideanSpace.single j (1 : ℝ)⟫_ℝ •
      (schrodMult τ ξ * (Fψ : R3 → ℂ) ξ))
    (F' := fun s ξ => Real.fourierChar ⟪ξ, x + s • EuclideanSpace.single j (1 : ℝ)⟫_ℝ •
      (((2 * π * ξ j : ℝ) : ℂ) * Complex.I * schrodMult τ ξ * (Fψ : R3 → ℂ) ξ))
    (bound := fun ξ => (2 * π) * (‖ξ‖ ^ 1 * ‖(Fψ : R3 → ℂ) ξ‖))
    (Eventually.of_forall fun s =>
      ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
        ((continuous_schrodMult τ).mul Fψ.continuous)).aestronglyMeasurable)
    (Fψ.integrable.norm.mono'
      ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
        ((continuous_schrodMult τ).mul Fψ.continuous)).aestronglyMeasurable
      (Eventually.of_forall fun ξ => by simp [Circle.smul_def, norm_fourierChar_coe, norm_schrodMult]))
    (by
      have hcξ : Continuous (fun ξ : R3 => (((2 * π * ξ j : ℝ) : ℂ) * Complex.I)) :=
        (Complex.continuous_ofReal.comp (continuous_const.mul (PiLp.continuous_apply 2 _ j))).mul continuous_const
      exact ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
        ((hcξ.mul (continuous_schrodMult τ)).mul Fψ.continuous)).aestronglyMeasurable)
    (Eventually.of_forall fun ξ s _ => by
      simp only [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, Complex.norm_I,
        norm_schrodMult, one_mul, mul_one, Complex.norm_real, Real.norm_eq_abs, pow_one]
      rw [abs_of_pos two_pos, abs_of_pos pi_pos]
      have hle : |ξ j| ≤ ‖ξ‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) ξ j
      calc 2 * π * |ξ j| * ‖(Fψ : R3 → ℂ) ξ‖
          = (2 * π) * (|ξ j| * ‖(Fψ : R3 → ℂ) ξ‖) := by ring
        _ ≤ (2 * π) * (‖ξ‖ * ‖(Fψ : R3 → ℂ) ξ‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) (by positivity))
    hdom
    (Eventually.of_forall fun ξ s _ => by
      have hinner : ∀ r : ℝ, ⟪ξ, x + r • EuclideanSpace.single j (1 : ℝ)⟫_ℝ = ⟪ξ, x⟫_ℝ + r * ξ j := fun r => by
        rw [inner_add_right, inner_smul_right, EuclideanSpace.inner_single_right]; simp
      have hchar_eq : ∀ r : ℝ, (Real.fourierChar ⟪ξ, x + r • EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℂ) =
          Complex.exp (2 * π * Complex.I * ((⟪ξ, x⟫_ℝ + r * ξ j : ℝ) : ℂ)) := fun r => by
        rw [Real.fourierChar_apply, hinner r]; congr 1; push_cast; ring
      have harg : HasDerivAt (fun r : ℝ => 2 * π * Complex.I * ((⟪ξ, x⟫_ℝ + r * ξ j : ℝ) : ℂ))
          (((2 * π * ξ j : ℝ) : ℂ) * Complex.I) s := by
        have h1 : HasDerivAt (fun r : ℝ => ⟪ξ, x⟫_ℝ + r * ξ j) (ξ j) s := by
          simpa using ((hasDerivAt_id s).mul_const (ξ j)).const_add ⟪ξ, x⟫_ℝ
        have h2 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1).const_mul (2 * π * Complex.I)
        have hvd : (2 * ↑π * Complex.I) * (Complex.ofRealCLM (ξ j)) =
            (((2 * π * ξ j : ℝ) : ℂ) * Complex.I) := by
          rw [Complex.ofRealCLM_apply]; push_cast; ring
        rwa [hvd] at h2
      have hexp := harg.cexp.mul_const (schrodMult τ ξ * (Fψ : R3 → ℂ) ξ)
      have hfun_eq : (fun r : ℝ => Complex.exp (2 * π * Complex.I * ((⟪ξ, x⟫_ℝ + r * ξ j : ℝ) : ℂ)) *
          (schrodMult τ ξ * (Fψ : R3 → ℂ) ξ)) =
          (fun r : ℝ => Real.fourierChar ⟪ξ, x + r • EuclideanSpace.single j 1⟫_ℝ •
            (schrodMult τ ξ * (Fψ : R3 → ℂ) ξ)) := by
        ext r; simp only [Circle.smul_def, smul_eq_mul, hchar_eq r]
      have hval_eq : Complex.exp (2 * π * Complex.I * ((⟪ξ, x⟫_ℝ + s * ξ j : ℝ) : ℂ)) *
          (((2 * π * ξ j : ℝ) : ℂ) * Complex.I) * (schrodMult τ ξ * (Fψ : R3 → ℂ) ξ) =
          Real.fourierChar ⟪ξ, x + s • EuclideanSpace.single j 1⟫_ℝ •
            (((2 * π * ξ j : ℝ) : ℂ) * Complex.I * schrodMult τ ξ * (Fψ : R3 → ℂ) ξ) := by
        simp only [Circle.smul_def, smul_eq_mul, hchar_eq s]; ring
      rw [← hfun_eq, ← hval_eq]; exact hexp)
  have h2 := hres.2
  simp only [zero_smul, add_zero] at h2
  exact h2

lemma hasDerivAt_schrodSchwartzD1_coord (ψ : SchwartzMap R3 ℂ) (j : Fin 3) (τ : ℝ) (x : R3) :
    HasDerivAt (fun s : ℝ => schrodSchwartzD1 ψ j τ (x + s • EuclideanSpace.single j (1 : ℝ)))
      (schrodSchwartzD2 ψ j τ x) 0 := by
  let Fψ : SchwartzMap R3 ℂ := 𝓕 ψ
  have hdom : Integrable (fun ξ : R3 => (4 * π ^ 2) * (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖)) volume :=
    (Fψ.integrable_pow_mul volume 2).const_mul (4 * π ^ 2)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := (0 : ℝ))
    (s := Set.univ) Filter.univ_mem
    (F := fun s ξ => Real.fourierChar ⟪ξ, x + s • EuclideanSpace.single j (1 : ℝ)⟫_ℝ •
      (((2 * π * ξ j : ℝ) : ℂ) * Complex.I * schrodMult τ ξ * (Fψ : R3 → ℂ) ξ))
    (F' := fun s ξ => Real.fourierChar ⟪ξ, x + s • EuclideanSpace.single j (1 : ℝ)⟫_ℝ •
      (((-(4 * π ^ 2 * (ξ j) ^ 2) : ℝ) : ℂ) * schrodMult τ ξ * (Fψ : R3 → ℂ) ξ))
    (bound := fun ξ => (4 * π ^ 2) * (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖))
    (Eventually.of_forall fun s => by
      have hcξ : Continuous (fun ξ : R3 => (((2 * π * ξ j : ℝ) : ℂ) * Complex.I)) :=
        (Complex.continuous_ofReal.comp (continuous_const.mul (PiLp.continuous_apply 2 _ j))).mul continuous_const
      exact ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
        ((hcξ.mul (continuous_schrodMult τ)).mul Fψ.continuous)).aestronglyMeasurable)
    (by
      have hdom1 : Integrable (fun ξ : R3 => (2 * π) * (‖ξ‖ ^ 1 * ‖(Fψ : R3 → ℂ) ξ‖)) volume :=
        (Fψ.integrable_pow_mul volume 1).const_mul (2 * π)
      have hcξ : Continuous (fun ξ : R3 => (((2 * π * ξ j : ℝ) : ℂ) * Complex.I)) :=
        (Complex.continuous_ofReal.comp (continuous_const.mul (PiLp.continuous_apply 2 _ j))).mul continuous_const
      refine hdom1.mono' ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
        ((hcξ.mul (continuous_schrodMult τ)).mul Fψ.continuous)).aestronglyMeasurable
        (Eventually.of_forall fun ξ => by
          simp only [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, Complex.norm_I,
            norm_schrodMult, one_mul, mul_one, Complex.norm_real, Real.norm_eq_abs, pow_one]
          rw [abs_of_pos two_pos, abs_of_pos pi_pos]
          have hle : |ξ j| ≤ ‖ξ‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) ξ j
          calc 2 * π * |ξ j| * ‖(Fψ : R3 → ℂ) ξ‖
              = (2 * π) * (|ξ j| * ‖(Fψ : R3 → ℂ) ξ‖) := by ring
            _ ≤ (2 * π) * (‖ξ‖ * ‖(Fψ : R3 → ℂ) ξ‖) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) (by positivity)))
    (by
      have hcξ : Continuous (fun ξ : R3 => (((-(4 * π ^ 2 * (ξ j) ^ 2) : ℝ) : ℂ))) :=
        Complex.continuous_ofReal.comp ((continuous_const.mul ((PiLp.continuous_apply 2 _ j).pow 2)).neg)
      exact ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
        ((hcξ.mul (continuous_schrodMult τ)).mul Fψ.continuous)).aestronglyMeasurable)
    (Eventually.of_forall fun ξ s _ => by
      simp only [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe,
        norm_schrodMult, one_mul, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg]
      rw [abs_of_nonneg (by positivity), mul_assoc]
      have hle : (ξ j) ^ 2 ≤ ‖ξ‖ ^ 2 := by
        have h1 : |ξ j| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) ξ j
        nlinarith [sq_abs (ξ j), abs_nonneg (ξ j), norm_nonneg ξ]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) (by positivity))
    hdom
    (Eventually.of_forall fun ξ s _ => by
      have hinner : ∀ r : ℝ, ⟪ξ, x + r • EuclideanSpace.single j (1 : ℝ)⟫_ℝ = ⟪ξ, x⟫_ℝ + r * ξ j := fun r => by
        rw [inner_add_right, inner_smul_right, EuclideanSpace.inner_single_right]; simp
      have hchar_eq : ∀ r : ℝ, (Real.fourierChar ⟪ξ, x + r • EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℂ) =
          Complex.exp (2 * π * Complex.I * ((⟪ξ, x⟫_ℝ + r * ξ j : ℝ) : ℂ)) := fun r => by
        rw [Real.fourierChar_apply, hinner r]; congr 1; push_cast; ring
      have harg : HasDerivAt (fun r : ℝ => 2 * π * Complex.I * ((⟪ξ, x⟫_ℝ + r * ξ j : ℝ) : ℂ))
          (((2 * π * ξ j : ℝ) : ℂ) * Complex.I) s := by
        have h1 : HasDerivAt (fun r : ℝ => ⟪ξ, x⟫_ℝ + r * ξ j) (ξ j) s := by
          simpa using ((hasDerivAt_id s).mul_const (ξ j)).const_add ⟪ξ, x⟫_ℝ
        have h2 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1).const_mul (2 * π * Complex.I)
        have hvd : (2 * ↑π * Complex.I) * (Complex.ofRealCLM (ξ j)) =
            (((2 * π * ξ j : ℝ) : ℂ) * Complex.I) := by
          rw [Complex.ofRealCLM_apply]; push_cast; ring
        rwa [hvd] at h2
      have hexp := harg.cexp.mul_const ((((2 * π * ξ j : ℝ) : ℂ) * Complex.I) * schrodMult τ ξ * (Fψ : R3 → ℂ) ξ)
      have hfun_eq : (fun r : ℝ => Complex.exp (2 * π * Complex.I * ((⟪ξ, x⟫_ℝ + r * ξ j : ℝ) : ℂ)) *
          ((((2 * π * ξ j : ℝ) : ℂ) * Complex.I) * schrodMult τ ξ * (Fψ : R3 → ℂ) ξ)) =
          (fun r : ℝ => Real.fourierChar ⟪ξ, x + r • EuclideanSpace.single j 1⟫_ℝ •
            (((2 * π * ξ j : ℝ) : ℂ) * Complex.I * schrodMult τ ξ * (Fψ : R3 → ℂ) ξ)) := by
        ext r; simp only [Circle.smul_def, smul_eq_mul, hchar_eq r]
      have hval_eq : Complex.exp (2 * π * Complex.I * ((⟪ξ, x⟫_ℝ + s * ξ j : ℝ) : ℂ)) *
          (((2 * π * ξ j : ℝ) : ℂ) * Complex.I) *
          ((((2 * π * ξ j : ℝ) : ℂ) * Complex.I) * schrodMult τ ξ * (Fψ : R3 → ℂ) ξ) =
          Real.fourierChar ⟪ξ, x + s • EuclideanSpace.single j 1⟫_ℝ •
            (((-(4 * π ^ 2 * (ξ j) ^ 2) : ℝ) : ℂ) * schrodMult τ ξ * (Fψ : R3 → ℂ) ξ) := by
        simp only [Circle.smul_def, smul_eq_mul, hchar_eq s]
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        push_cast
        calc Complex.exp (2 * π * Complex.I * (↑⟪ξ, x⟫_ℝ + ↑s * ↑(ξ j))) *
                (2 * ↑π * ↑(ξ j) * Complex.I) * (2 * ↑π * ↑(ξ j) * Complex.I * schrodMult τ ξ * Fψ ξ)
            = Complex.exp (2 * π * Complex.I * (↑⟪ξ, x⟫_ℝ + ↑s * ↑(ξ j))) *
                (4 * ↑π ^ 2 * ↑(ξ j) ^ 2 * (Complex.I * Complex.I) * schrodMult τ ξ * Fψ ξ) := by ring
          _ = Complex.exp (2 * π * Complex.I * (↑⟪ξ, x⟫_ℝ + ↑s * ↑(ξ j))) *
                (-(4 * ↑π ^ 2 * ↑(ξ j) ^ 2) * schrodMult τ ξ * Fψ ξ) := by rw [hI2]; ring
      rw [← hfun_eq, ← hval_eq]; exact hexp)
  have h2 := hres.2
  simp only [zero_smul, add_zero] at h2
  exact h2

lemma schrodSchwartzDt_eq_I_mul_sum_D2 (ψ : SchwartzMap R3 ℂ) (τ : ℝ) (x : R3) :
    schrodSchwartzDt ψ τ x = Complex.I * ∑ j : Fin 3, schrodSchwartzD2 ψ j τ x := by
  let Fψ : SchwartzMap R3 ℂ := 𝓕 ψ
  have hint_j : ∀ j : Fin 3, Integrable (fun ξ : R3 =>
      Real.fourierChar ⟪ξ, x⟫_ℝ • (((-(4 * π ^ 2 * (ξ j) ^ 2) : ℝ) : ℂ) * schrodMult τ ξ * (Fψ : R3 → ℂ) ξ)) volume := by
    intro j
    have hdom : Integrable (fun ξ : R3 => (4 * π ^ 2) * (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖)) volume :=
      (Fψ.integrable_pow_mul volume 2).const_mul (4 * π ^ 2)
    have hcξ : Continuous (fun ξ : R3 => (((-(4 * π ^ 2 * (ξ j) ^ 2) : ℝ) : ℂ))) :=
      Complex.continuous_ofReal.comp ((continuous_const.mul ((PiLp.continuous_apply 2 _ j).pow 2)).neg)
    refine hdom.mono' ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
      ((hcξ.mul (continuous_schrodMult τ)).mul Fψ.continuous)).aestronglyMeasurable
      (Eventually.of_forall fun ξ => by
        simp only [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe,
          norm_schrodMult, one_mul, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg]
        rw [abs_of_nonneg (by positivity), mul_assoc]
        have hle : (ξ j) ^ 2 ≤ ‖ξ‖ ^ 2 := by
          have h1 : |ξ j| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) ξ j
          nlinarith [sq_abs (ξ j), abs_nonneg (ξ j), norm_nonneg ξ]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) (by positivity))
  unfold schrodSchwartzDt schrodSchwartzD2
  rw [← integral_finsetSum _ fun j _ => hint_j j, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  have hnorm_sq : ∑ j : Fin 3, (ξ j) ^ 2 = ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  simp only [Circle.smul_def, smul_eq_mul, Finset.mul_sum]
  have hsum_c : (∑ j : Fin 3, (((-(4 * π ^ 2 * (ξ j) ^ 2) : ℝ) : ℂ))) =
      (((-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_sum]
    congr 1
    rw [← hnorm_sq, Finset.sum_neg_distrib, ← Finset.mul_sum]
  calc (Real.fourierChar ⟪ξ, x⟫_ℝ : ℂ) * (((-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I * schrodMult τ ξ * (Fψ : R3 → ℂ) ξ)
      = Complex.I * ((Real.fourierChar ⟪ξ, x⟫_ℝ : ℂ) * (∑ j : Fin 3, (((-(4 * π ^ 2 * (ξ j) ^ 2) : ℝ) : ℂ))) *
          schrodMult τ ξ * (Fψ : R3 → ℂ) ξ) := by rw [hsum_c]; ring
    _ = ∑ j : Fin 3, Complex.I * ((Real.fourierChar ⟪ξ, x⟫_ℝ : ℂ) * (((-(4 * π ^ 2 * (ξ j) ^ 2) : ℝ) : ℂ) *
          schrodMult τ ξ * (Fψ : R3 → ℂ) ξ)) := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring

/-- Time-uniform `L²` norm of `schrodSchwartz` and `schrodSchwartzD1` via Plancherel. -/
lemma schrodSchwartz_L2_const (ψ : SchwartzMap R3 ℂ) (τ : ℝ) :
    Integrable (fun x : R3 => ‖schrodSchwartz ψ τ x‖ ^ 2) volume ∧
    ∫ x : R3, ‖schrodSchwartz ψ τ x‖ ^ 2 = ‖ψ.toLp 2 volume‖ ^ 2 := by
  have hae := schrodSchwartz_ae_eq ψ τ
  have hmem : MemLp (schrodSchwartz ψ τ) 2 volume := (Lp.memLp _).ae_eq hae
  refine ⟨hmem.norm.integrable_sq, ?_⟩
  have h1 : ∫⁻ x, ENNReal.ofReal (‖schrodSchwartz ψ τ x‖ ^ 2) =
      ∫⁻ x, ENNReal.ofReal (‖(ψ.toLp 2 volume : R3 → ℂ) x‖ ^ 2) := by
    have h2 := schrodFun_L2_isometry τ (Lp.memLp (ψ.toLp 2 volume))
    rw [schrodFun_of_memLp τ (Lp.memLp _), Lp.toLp_coeFn] at h2
    rw [← h2]
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with x hx; rw [hx]
  have h2 : ∫⁻ x, ENNReal.ofReal (‖(ψ.toLp 2 volume : R3 → ℂ) x‖ ^ 2) =
      ENNReal.ofReal (‖ψ.toLp 2 volume‖ ^ 2) := by
    have hlp : eLpNorm (ψ.toLp 2 volume : R3 → ℂ) 2 volume =
        (∫⁻ x, ENNReal.ofReal (‖(ψ.toLp 2 volume : R3 → ℂ) x‖ ^ 2)) ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_ofNat]
      congr 1; refine lintegral_congr fun x => ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), rpow_two]
    rw [Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), hlp, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [h2, ← ofReal_integral_eq_lintegral_ofReal hmem.norm.integrable_sq
    (Eventually.of_forall fun _ => sq_nonneg _)] at h1
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)).mp h1

lemma schrodSchwartzD1_L2_const (ψ : SchwartzMap R3 ℂ) (j : Fin 3) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : ℝ,
      Integrable (fun x : R3 => ‖schrodSchwartzD1 ψ j τ x‖ ^ 2) volume ∧
      ∫ x : R3, ‖schrodSchwartzD1 ψ j τ x‖ ^ 2 = M := by
  let Fψ : SchwartzMap R3 ℂ := 𝓕 ψ
  let g0 : R3 → ℂ := fun ξ => (((2 * π * ξ j : ℝ) : ℂ) * Complex.I) * (Fψ : R3 → ℂ) ξ
  have hg0_cont : Continuous g0 :=
    ((Complex.continuous_ofReal.comp (continuous_const.mul (PiLp.continuous_apply 2 _ j))).mul continuous_const).mul Fψ.continuous
  have hg0_L1 : Integrable g0 volume := by
    have hdom : Integrable (fun ξ : R3 => (2 * π) * (‖ξ‖ ^ 1 * ‖(Fψ : R3 → ℂ) ξ‖)) volume :=
      (Fψ.integrable_pow_mul volume 1).const_mul (2 * π)
    refine hdom.mono' hg0_cont.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    dsimp only [g0]
    simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, pow_one]
    rw [abs_of_pos two_pos, abs_of_pos pi_pos]
    have hle : |ξ j| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) ξ j
    calc 2 * π * |ξ j| * ‖(Fψ : R3 → ℂ) ξ‖
        = (2 * π) * (|ξ j| * ‖(Fψ : R3 → ℂ) ξ‖) := by ring
      _ ≤ (2 * π) * (‖ξ‖ * ‖(Fψ : R3 → ℂ) ξ‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) (by positivity)
  have hg0_L2 : MemLp g0 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hg0_cont.aestronglyMeasurable]
    obtain ⟨C, hC⟩ := Fψ.decay' 0 0
    set B := max C 0
    have hdom : Integrable (fun ξ : R3 => (4 * π ^ 2 * B) * (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖)) volume :=
      (Fψ.integrable_pow_mul volume 2).const_mul (4 * π ^ 2 * B)
    refine hdom.mono' (hg0_cont.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [g0]
    simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    rw [abs_of_pos two_pos, abs_of_pos pi_pos, sq_abs]
    have hB : ‖(Fψ : R3 → ℂ) ξ‖ ≤ B := by
      have hx := hC ξ; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hx
      exact hx.trans (le_max_left _ _)
    have hle : (ξ j) ^ 2 ≤ ‖ξ‖ ^ 2 := by
      have h1 : |ξ j| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) ξ j
      nlinarith [sq_abs (ξ j), abs_nonneg (ξ j), norm_nonneg ξ]
    have hle2 : (ξ j) ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖ ^ 2 ≤ B * (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖) := by
      calc (ξ j) ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖ ^ 2
          = (ξ j) ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖ * ‖(Fψ : R3 → ℂ) ξ‖ := by ring
        _ ≤ ‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖ * B :=
            mul_le_mul (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) hB (norm_nonneg _) (by positivity)
        _ = B * (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖) := by ring
    calc 2 ^ 2 * π ^ 2 * (ξ j) ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖ ^ 2
        = 4 * π ^ 2 * ((ξ j) ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖ ^ 2) := by ring
      _ ≤ 4 * π ^ 2 * (B * (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖)) :=
          mul_le_mul_of_nonneg_left hle2 (by positivity)
      _ = 4 * π ^ 2 * B * (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖) := by ring
  refine ⟨‖hg0_L2.toLp g0‖ ^ 2, sq_nonneg _, fun τ => ?_⟩
  let gτ : R3 → ℂ := fun ξ => schrodMult τ ξ * g0 ξ
  have hgτ_L1 : Integrable gτ volume :=
    hg0_L1.norm.mono' ((measurable_schrodMult τ).aestronglyMeasurable.mul hg0_cont.aestronglyMeasurable)
      (Eventually.of_forall fun ξ => by dsimp only [gτ]; rw [norm_mul, norm_schrodMult, one_mul])
  have hgτ_L2 : MemLp gτ 2 volume :=
    hg0_L2.mono ((measurable_schrodMult τ).aestronglyMeasurable.mul hg0_cont.aestronglyMeasurable)
      (Eventually.of_forall fun ξ => by dsimp only [gτ]; rw [norm_mul, norm_schrodMult, one_mul])
  have hae : (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hgτ_L2.toLp gτ) : L2R3) : R3 → ℂ) =ᵐ[volume]
      schrodSchwartzD1 ψ j τ := by
    refine (fourierInvL2_eq_ae_fourierInv hgτ_L1 hgτ_L2).trans (Eventually.of_forall fun x => ?_)
    rw [Real.fourierInv_eq]
    unfold schrodSchwartzD1
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only [gτ, g0]
    congr 1; ring
  have hmem : MemLp (schrodSchwartzD1 ψ j τ) 2 volume := (Lp.memLp _).ae_eq hae
  refine ⟨hmem.norm.integrable_sq, ?_⟩
  have hnorm_eq : ‖(Lp.fourierTransformₗᵢ R3 ℂ).symm (hgτ_L2.toLp gτ)‖ = ‖hg0_L2.toLp g0‖ := by
    rw [(Lp.fourierTransformₗᵢ R3 ℂ).symm.norm_map]
    have hmult : hgτ_L2.toLp gτ = schrodMultL2 τ (hg0_L2.toLp g0) := by
      apply Lp.ext
      filter_upwards [hgτ_L2.coeFn_toLp, schrodMultL2_coeFn τ (hg0_L2.toLp g0), hg0_L2.coeFn_toLp] with ξ h1 h2 h3
      rw [h1, h2, h3]
    rw [hmult, (schrodMultL2 τ).norm_map]
  have h1 : ∫⁻ x, ENNReal.ofReal (‖schrodSchwartzD1 ψ j τ x‖ ^ 2) =
      ENNReal.ofReal (‖hg0_L2.toLp g0‖ ^ 2) := by
    rw [← hnorm_eq]
    have hcongr : ∫⁻ x, ENNReal.ofReal (‖schrodSchwartzD1 ψ j τ x‖ ^ 2) =
        ∫⁻ x, ENNReal.ofReal (‖(((Lp.fourierTransformₗᵢ R3 ℂ).symm (hgτ_L2.toLp gτ) : L2R3) : R3 → ℂ) x‖ ^ 2) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with x hx; rw [hx]
    rw [hcongr]
    have hlp : eLpNorm (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hgτ_L2.toLp gτ) : L2R3) : R3 → ℂ) 2 volume =
        (∫⁻ x, ENNReal.ofReal (‖(((Lp.fourierTransformₗᵢ R3 ℂ).symm (hgτ_L2.toLp gτ) : L2R3) : R3 → ℂ) x‖ ^ 2)) ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_ofNat]
      congr 1; refine lintegral_congr fun x => ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), rpow_two]
    rw [Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), hlp, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [← ofReal_integral_eq_lintegral_ofReal hmem.norm.integrable_sq
    (Eventually.of_forall fun _ => sq_nonneg _)] at h1
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)).mp h1

/- 3D integration by parts for compactly supported C² test functions -/

lemma laplacian_eq_sum_second_coord_deriv {u : R3 → ℂ} (hu : ContDiff ℝ 2 u) (x : R3) :
    Δ u x = ∑ j : Fin 3,
      deriv (fun s : ℝ => deriv (fun r : ℝ => u ((x + s • EuclideanSpace.single j 1) +
        r • EuclideanSpace.single j 1)) 0) 0 := by
  have hlap := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin 3) ℝ)) x
  rw [hlap]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.basisFun_apply]
  set v : R3 := EuclideanSpace.single j 1
  rw [iteratedFDeriv_two_apply]
  have h1 : ∀ y : R3, deriv (fun r : ℝ => u (y + r • v)) 0 = fderiv ℝ u y v := fun y => by
    have hline : HasDerivAt (fun r : ℝ => y + r • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add y
    have hfd : HasFDerivAt u (fderiv ℝ u y) (y + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]
      exact (hu.differentiable (by norm_num) y).hasFDerivAt
    exact (hfd.comp_hasDerivAt 0 hline).deriv
  simp_rw [h1]
  have hfd_u : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (m := 1) (by norm_num)
  have hline : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add x
  have hfd2 : HasFDerivAt (fun y : R3 => fderiv ℝ u y v)
      ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ u) x)) (x + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp x
      (hfd_u.differentiable (by simp) x).hasFDerivAt
  have hcomp : HasDerivAt (fun s : ℝ => fderiv ℝ u (x + s • v) v)
      (fderiv ℝ (fderiv ℝ u) x v v) 0 := by
    simpa [Function.comp_def] using hfd2.comp_hasDerivAt 0 hline
  exact hcomp.deriv.symm

lemma hasCompactSupport_fderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : R3 → F} (hf : HasCompactSupport f) (v : R3) :
    HasCompactSupport (fun x => fderiv ℝ f x v) :=
  (hf.fderiv ℝ).comp_left (g := fun L : R3 →L[ℝ] F => L v) rfl

lemma contDiff_one_fderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : R3 → F} (hf : ContDiff ℝ 2 f) (v : R3) :
    ContDiff ℝ 1 (fun x => fderiv ℝ f x v) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

lemma ibp_line_twice {g u : R3 → ℂ} (hg : ContDiff ℝ 2 g) (hg_supp : HasCompactSupport g)
    (hu : ContDiff ℝ 2 u) (j : Fin 3) (x₀ : R3) :
    ∫ t : ℝ, g (x₀ + t • EuclideanSpace.single j (1 : ℝ)) *
        fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single j (1 : ℝ)))
          (x₀ + t • EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
    ∫ t : ℝ, fderiv ℝ (fun y => fderiv ℝ g y (EuclideanSpace.single j (1 : ℝ)))
          (x₀ + t • EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) *
        u (x₀ + t • EuclideanSpace.single j (1 : ℝ)) := by
  set v : R3 := EuclideanSpace.single j (1 : ℝ)
  let dg : R3 → ℂ := fun y => fderiv ℝ g y v
  let d2g : R3 → ℂ := fun y => fderiv ℝ dg y v
  let du : R3 → ℂ := fun y => fderiv ℝ u y v
  let d2u : R3 → ℂ := fun y => fderiv ℝ du y v
  have hdg_cd : ContDiff ℝ 1 dg := contDiff_one_fderiv_apply hg v
  have hdu_cd : ContDiff ℝ 1 du := contDiff_one_fderiv_apply hu v
  have hdg_cont : Continuous dg := hdg_cd.continuous
  have hd2g_cont : Continuous d2g := (hdg_cd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdu_cont : Continuous du := hdu_cd.continuous
  have hd2u_cont : Continuous d2u := (hdu_cd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdg_supp : HasCompactSupport dg := hasCompactSupport_fderiv_apply hg_supp v
  have hd2g_supp : HasCompactSupport d2g := hasCompactSupport_fderiv_apply hdg_supp v
  let a : ℝ → ℂ := fun t => g (x₀ + t • v)
  let a' : ℝ → ℂ := fun t => dg (x₀ + t • v)
  let a'' : ℝ → ℂ := fun t => d2g (x₀ + t • v)
  let b : ℝ → ℂ := fun t => u (x₀ + t • v)
  let b' : ℝ → ℂ := fun t => du (x₀ + t • v)
  let b'' : ℝ → ℂ := fun t => d2u (x₀ + t • v)
  have hline_at : ∀ t : ℝ, HasDerivAt (fun s : ℝ => x₀ + s • v) v t := fun t => by
    simpa using (hasDerivAt_id t).smul_const v |>.const_add x₀
  have ha_der : ∀ t, HasDerivAt a (a' t) t := fun t =>
    (hg.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (hline_at t)
  have ha'_der : ∀ t, HasDerivAt a' (a'' t) t := fun t =>
    (hdg_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hline_at t)
  have hb_der : ∀ t, HasDerivAt b (b' t) t := fun t =>
    (hu.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (hline_at t)
  have hb'_der : ∀ t, HasDerivAt b' (b'' t) t := fun t =>
    (hdu_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hline_at t)
  have hsupp_slice : ∀ {φ : R3 → ℂ}, HasCompactSupport φ → HasCompactSupport (fun t : ℝ => φ (x₀ + t • v)) := by
    intro φ hφ
    obtain ⟨R, hR⟩ := hφ.isBounded.subset_closedBall (0 : R3)
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(max R 0 + ‖x₀‖)) (b := max R 0 + ‖x₀‖)) ?_
    intro t ht
    have hmem : x₀ + t • v ∈ tsupport φ := subset_tsupport φ ht
    have hleR : ‖x₀ + t • v‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
    have habs : |t| ≤ ‖x₀ + t • v‖ + ‖x₀‖ := by
      have h1 : |t| = ‖t • v‖ := by
        rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
      calc |t| = ‖t • v‖ := h1
        _ = ‖(x₀ + t • v) - x₀‖ := by congr 1; abel
        _ ≤ ‖x₀ + t • v‖ + ‖x₀‖ := norm_sub_le (x₀ + t • v) x₀
    exact abs_le.mp (by linarith [le_max_left R 0])
  have hcont_line : Continuous (fun t : ℝ => x₀ + t • v) := continuous_const.add (continuous_id.smul continuous_const)
  have ha_supp : HasCompactSupport a := hsupp_slice hg_supp
  have ha'_supp : HasCompactSupport a' := hsupp_slice hdg_supp
  have ha''_supp : HasCompactSupport a'' := hsupp_slice hd2g_supp
  have step1 : ∫ t : ℝ, a t * b'' t = - ∫ t : ℝ, a' t * b' t :=
    MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun t _ => ha_der t) (fun t _ => hb'_der t)
      (((hg.continuous.comp hcont_line).mul (hd2u_cont.comp hcont_line)).integrable_of_hasCompactSupport ha_supp.mul_right)
      (((hdg_cont.comp hcont_line).mul (hdu_cont.comp hcont_line)).integrable_of_hasCompactSupport ha'_supp.mul_right)
      (((hg.continuous.comp hcont_line).mul (hdu_cont.comp hcont_line)).integrable_of_hasCompactSupport ha_supp.mul_right)
  have step2 : ∫ t : ℝ, a' t * b' t = - ∫ t : ℝ, a'' t * b t :=
    MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun t _ => ha'_der t) (fun t _ => hb_der t)
      (((hdg_cont.comp hcont_line).mul (hdu_cont.comp hcont_line)).integrable_of_hasCompactSupport ha'_supp.mul_right)
      (((hd2g_cont.comp hcont_line).mul (hu.continuous.comp hcont_line)).integrable_of_hasCompactSupport ha''_supp.mul_right)
      (((hdg_cont.comp hcont_line).mul (hu.continuous.comp hcont_line)).integrable_of_hasCompactSupport ha'_supp.mul_right)
  rw [step1, step2, neg_neg]

lemma ibp_coord_twice_3d {g u : R3 → ℂ} (hg : ContDiff ℝ 2 g) (hg_supp : HasCompactSupport g)
    (hu : ContDiff ℝ 2 u) (j : Fin 3) :
    ∫ x : R3, g x *
        deriv (fun s : ℝ => deriv (fun r : ℝ => u ((x + s • EuclideanSpace.single j 1) +
          r • EuclideanSpace.single j 1)) 0) 0 =
    ∫ x : R3,
        deriv (fun s : ℝ => deriv (fun r : ℝ => g ((x + s • EuclideanSpace.single j 1) +
          r • EuclideanSpace.single j 1)) 0) 0 * u x := by
  set v : R3 := EuclideanSpace.single j (1 : ℝ)
  have hd1 : ∀ (f : R3 → ℂ), ContDiff ℝ 1 f → ∀ y : R3,
      deriv (fun r : ℝ => f (y + r • v)) 0 = fderiv ℝ f y v := fun f hf y => by
    have hline : HasDerivAt (fun r : ℝ => y + r • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add y
    have hfd : HasFDerivAt f (fderiv ℝ f y) (y + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]; exact (hf.differentiable (by simp) y).hasFDerivAt
    exact (hfd.comp_hasDerivAt 0 hline).deriv
  have hd2 : ∀ (f : R3 → ℂ), ContDiff ℝ 2 f → ∀ y : R3,
      deriv (fun s : ℝ => deriv (fun r : ℝ => f ((y + s • v) + r • v)) 0) 0 =
        fderiv ℝ (fun z => fderiv ℝ f z v) y v := fun f hf y => by
    simp_rw [hd1 f (hf.of_le (by norm_num))]
    exact hd1 (fun z => fderiv ℝ f z v) (contDiff_one_fderiv_apply hf v) y
  simp_rw [hd2 u hu, hd2 g hg]
  have hdg_cd : ContDiff ℝ 1 (fun y => fderiv ℝ g y v) := contDiff_one_fderiv_apply hg v
  have hdu_cd : ContDiff ℝ 1 (fun y => fderiv ℝ u y v) := contDiff_one_fderiv_apply hu v
  have hd2g_cont : Continuous (fun y : R3 => fderiv ℝ (fun z => fderiv ℝ g z v) y v) :=
    (hdg_cd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd2u_cont : Continuous (fun y : R3 => fderiv ℝ (fun z => fderiv ℝ u z v) y v) :=
    (hdu_cd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd2g_supp : HasCompactSupport (fun y : R3 => fderiv ℝ (fun z => fderiv ℝ g z v) y v) :=
    hasCompactSupport_fderiv_apply (hasCompactSupport_fderiv_apply hg_supp v) v
  have hint_lhs : Integrable (fun x : R3 => g x * fderiv ℝ (fun z => fderiv ℝ u z v) x v) volume :=
    (hg.continuous.mul hd2u_cont).integrable_of_hasCompactSupport (hg_supp.mul_right)
  have hint_rhs : Integrable (fun x : R3 => fderiv ℝ (fun z => fderiv ℝ g z v) x v * u x) volume :=
    (hd2g_cont.mul hu.continuous).integrable_of_hasCompactSupport (hd2g_supp.mul_right)
  let e_j : R3 ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) j)
  have he_mp : MeasurePreserving e_j (volume : Measure R3) ((volume : Measure ℝ).prod volume) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) j)
  have hrewrite : ∀ (F : R3 → ℂ), Integrable F volume →
      ∫ x : R3, F x = ∫ y : Fin 2 → ℝ, ∫ t : ℝ, F (e_j.symm (t, y)) := fun F hF => by
    rw [← he_mp.symm.integral_comp e_j.symm.measurableEmbedding F]
    have hF' : Integrable (fun p : ℝ × (Fin 2 → ℝ) => F (e_j.symm p)) (volume.prod volume) :=
      (he_mp.symm.integrable_comp_emb e_j.symm.measurableEmbedding).mpr hF
    rw [integral_prod_symm _ hF']
  rw [hrewrite _ hint_lhs, hrewrite _ hint_rhs]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hslice : ∀ t : ℝ, e_j.symm (t, y) = e_j.symm (0, y) + t • v := fun t => by
    ext i
    dsimp only [e_j, MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply,
      MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp,
      MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp [v]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
      simp [v, Fin.succAbove_ne]
  have hL : ∫ t : ℝ, g (e_j.symm (t, y)) * fderiv ℝ (fun z => fderiv ℝ u z v) (e_j.symm (t, y)) v =
      ∫ t : ℝ, g (e_j.symm (0, y) + t • v) * fderiv ℝ (fun z => fderiv ℝ u z v) (e_j.symm (0, y) + t • v) v :=
    integral_congr_ae (Eventually.of_forall fun t => by dsimp only; rw [hslice t])
  have hR : ∫ t : ℝ, fderiv ℝ (fun z => fderiv ℝ g z v) (e_j.symm (t, y)) v * u (e_j.symm (t, y)) =
      ∫ t : ℝ, fderiv ℝ (fun z => fderiv ℝ g z v) (e_j.symm (0, y) + t • v) v * u (e_j.symm (0, y) + t • v) :=
    integral_congr_ae (Eventually.of_forall fun t => by dsimp only; rw [hslice t])
  dsimp only
  rw [hL, hR]
  exact ibp_line_twice hg hg_supp hu j (e_j.symm (0, y))

/- Smooth radial cutoff `χ_R` and its derivative bounds -/

noncomputable def cutoffBump : ContDiffBump (0 : R3) where
  rIn := 1
  rOut := 2
  rIn_pos := one_pos
  rIn_lt_rOut := by norm_num

noncomputable def cutoffFun (R : ℝ) (x : R3) : ℝ :=
  cutoffBump (R⁻¹ • x)

lemma contDiff_cutoffFun (R : ℝ) : ContDiff ℝ 2 (cutoffFun R) :=
  (cutoffBump.contDiff (n := 2)).comp (contDiff_id.const_smul R⁻¹)

lemma cutoffFun_nonneg (R : ℝ) (x : R3) : 0 ≤ cutoffFun R x := cutoffBump.nonneg
lemma cutoffFun_le_one (R : ℝ) (x : R3) : cutoffFun R x ≤ 1 := cutoffBump.le_one

lemma cutoffFun_eq_one_of_norm_le {R : ℝ} (hR : 0 < R) {x : R3} (hx : ‖x‖ ≤ R) :
    cutoffFun R x = 1 := by
  apply cutoffBump.one_of_mem_closedBall
  simp only [cutoffBump, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hR, inv_mul_le_iff₀ hR, mul_one]
  exact hx

lemma cutoffFun_eq_zero_of_le_norm {R : ℝ} (hR : 0 < R) {x : R3} (hx : 2 * R ≤ ‖x‖) :
    cutoffFun R x = 0 := by
  apply cutoffBump.zero_of_le_dist
  simp only [cutoffBump, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR,
    le_inv_mul_iff₀ hR]
  linarith

lemma hasCompactSupport_cutoffFun {R : ℝ} (hR : 0 < R) : HasCompactSupport (cutoffFun R) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) (2 * R)) ?_
  intro x hx
  simp only [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt; push Not at hgt
  exact hx (cutoffFun_eq_zero_of_le_norm hR hgt.le)

lemma cutoffFun_deriv_eq_zero_of_not_annulus {R : ℝ} (hR : 0 < R) (j : Fin 3) {x : R3}
    (hor : ‖x‖ < R ∨ 2 * R < ‖x‖) :
    deriv (fun s : ℝ => cutoffFun R (x + s • EuclideanSpace.single j (1 : ℝ))) 0 = 0 ∧
    deriv (fun s : ℝ => deriv (fun r : ℝ => cutoffFun R ((x + s • EuclideanSpace.single j (1 : ℝ)) +
      r • EuclideanSpace.single j (1 : ℝ))) 0) 0 = 0 := by
  set v : R3 := EuclideanSpace.single j (1 : ℝ)
  have hev_const : ∃ c : ℝ, cutoffFun R =ᶠ[𝓝 x] fun _ => c := by
    rcases hor with hlt | hgt
    · refine ⟨1, Filter.eventually_of_mem
        ((Metric.isOpen_ball (x := (0 : R3)) (ε := R)).mem_nhds
          (by simpa [Metric.mem_ball, dist_zero_right] using hlt)) fun y hy => ?_⟩
      exact cutoffFun_eq_one_of_norm_le hR (by rw [Metric.mem_ball, dist_zero_right] at hy; exact hy.le)
    · refine ⟨0, Filter.eventually_of_mem
        ((Metric.isClosed_closedBall (x := (0 : R3)) (ε := 2 * R)).isOpen_compl.mem_nhds
          (by simp [Metric.mem_closedBall, dist_zero_right, not_le.mpr hgt])) fun y hy => ?_⟩
      exact cutoffFun_eq_zero_of_le_norm hR (by simp [Metric.mem_closedBall, dist_zero_right] at hy; linarith)
  obtain ⟨c, hc⟩ := hev_const
  have hd1_zero : ∀ᶠ y in 𝓝 x, deriv (fun s : ℝ => cutoffFun R (y + s • v)) 0 = 0 := by
    filter_upwards [hc.eventually_nhds] with y hy
    have h1 : (fun s : ℝ => cutoffFun R (y + s • v)) =ᶠ[𝓝 (0 : ℝ)] fun _ => c := by
      have hcont : Tendsto (fun s : ℝ => y + s • v) (𝓝 (0 : ℝ)) (𝓝 (y + (0 : ℝ) • v)) :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      rw [zero_smul, add_zero] at hcont
      exact hcont.eventually hy
    rw [h1.deriv_eq, deriv_const]
  refine ⟨hd1_zero.self_of_nhds, ?_⟩
  have h2 : (fun s : ℝ => deriv (fun r : ℝ => cutoffFun R ((x + s • v) + r • v)) 0) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
    have hcont : Tendsto (fun s : ℝ => x + s • v) (𝓝 (0 : ℝ)) (𝓝 (x + (0 : ℝ) • v)) :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    rw [zero_smul, add_zero] at hcont
    exact hcont.eventually hd1_zero
  rw [h2.deriv_eq, deriv_const]

lemma cutoffFun_deriv_bounds :
    ∃ M : ℝ, 0 < M ∧ ∀ (R : ℝ), 0 < R → ∀ (j : Fin 3) (x : R3),
      (‖x‖ < R ∨ 2 * R < ‖x‖ →
        deriv (fun s : ℝ => cutoffFun R (x + s • EuclideanSpace.single j (1 : ℝ))) 0 = 0 ∧
        deriv (fun s : ℝ => deriv (fun r : ℝ => cutoffFun R ((x + s • EuclideanSpace.single j (1 : ℝ)) +
          r • EuclideanSpace.single j (1 : ℝ))) 0) 0 = 0) ∧
      |deriv (fun s : ℝ => cutoffFun R (x + s • EuclideanSpace.single j (1 : ℝ))) 0| ≤ M / R ∧
      |deriv (fun s : ℝ => deriv (fun r : ℝ => cutoffFun R ((x + s • EuclideanSpace.single j (1 : ℝ)) +
        r • EuclideanSpace.single j (1 : ℝ))) 0) 0| ≤ M / R ^ 2 := by
  have hχ_cd : ContDiff ℝ 2 cutoffBump := cutoffBump.contDiff (n := 2)
  have hbd1 : ∀ j : Fin 3, ∃ M : ℝ, ∀ y : R3, |fderiv ℝ cutoffBump y (EuclideanSpace.single j (1 : ℝ))| ≤ M := by
    intro j
    have hc : Continuous (fun y : R3 => fderiv ℝ cutoffBump y (EuclideanSpace.single j (1 : ℝ))) :=
      (contDiff_one_fderiv_apply hχ_cd (EuclideanSpace.single j (1 : ℝ))).continuous
    have hsupp : HasCompactSupport (fun y : R3 => fderiv ℝ cutoffBump y (EuclideanSpace.single j (1 : ℝ))) :=
      hasCompactSupport_fderiv_apply cutoffBump.hasCompactSupport _
    obtain ⟨M, hM⟩ := hsupp.exists_bound_of_continuous hc
    exact ⟨M, fun y => by simpa [Real.norm_eq_abs] using hM y⟩
  have hbd2 : ∀ j : Fin 3, ∃ M : ℝ, ∀ y : R3,
      |fderiv ℝ (fun z => fderiv ℝ cutoffBump z (EuclideanSpace.single j (1 : ℝ))) y
        (EuclideanSpace.single j (1 : ℝ))| ≤ M := by
    intro j
    set v : R3 := EuclideanSpace.single j (1 : ℝ)
    have hd1_cd : ContDiff ℝ 1 (fun z => fderiv ℝ cutoffBump z v) := contDiff_one_fderiv_apply hχ_cd v
    have hc : Continuous (fun y : R3 => fderiv ℝ (fun z => fderiv ℝ cutoffBump z v) y v) :=
      (hd1_cd.continuous_fderiv (by simp)).clm_apply continuous_const
    have hsupp : HasCompactSupport (fun y : R3 => fderiv ℝ (fun z => fderiv ℝ cutoffBump z v) y v) :=
      hasCompactSupport_fderiv_apply (hasCompactSupport_fderiv_apply cutoffBump.hasCompactSupport v) v
    obtain ⟨M, hM⟩ := hsupp.exists_bound_of_continuous hc
    exact ⟨M, fun y => by simpa [Real.norm_eq_abs] using hM y⟩
  choose M1 hM1 using hbd1
  choose M2 hM2 using hbd2
  set M : ℝ := max 1 (Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ fun j : Fin 3 => max (M1 j) (M2 j))
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hM1_le : ∀ j : Fin 3, M1 j ≤ M := fun j =>
    (le_max_left _ _).trans ((Finset.le_sup' (fun k : Fin 3 => max (M1 k) (M2 k)) (Finset.mem_univ j)).trans (le_max_right _ _))
  have hM2_le : ∀ j : Fin 3, M2 j ≤ M := fun j =>
    (le_max_right _ _).trans ((Finset.le_sup' (fun k : Fin 3 => max (M1 k) (M2 k)) (Finset.mem_univ j)).trans (le_max_right _ _))
  refine ⟨M, hM_pos, fun R hR j x => ?_⟩
  set v : R3 := EuclideanSpace.single j (1 : ℝ)
  have hd1_eq : ∀ y : R3, deriv (fun s : ℝ => cutoffFun R (y + s • v)) 0 =
      R⁻¹ * fderiv ℝ cutoffBump (R⁻¹ • y) v := fun y => by
    have hline : HasDerivAt (fun s : ℝ => R⁻¹ • (y + s • v)) (R⁻¹ • v) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => y + s • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add y
      exact h1.const_smul R⁻¹
    have hfd : HasFDerivAt cutoffBump (fderiv ℝ cutoffBump (R⁻¹ • y)) (R⁻¹ • (y + (0 : ℝ) • v)) := by
      rw [zero_smul, add_zero]; exact (hχ_cd.differentiable (by norm_num) _).hasFDerivAt
    have hcomp := hfd.comp_hasDerivAt 0 hline
    change deriv (cutoffBump ∘ fun s : ℝ => R⁻¹ • (y + s • v)) 0 = _
    rw [hcomp.deriv, map_smul, smul_eq_mul]
  have hd2_eq : deriv (fun s : ℝ => deriv (fun r : ℝ => cutoffFun R ((x + s • v) + r • v)) 0) 0 =
      R⁻¹ * R⁻¹ * fderiv ℝ (fun z => fderiv ℝ cutoffBump z v) (R⁻¹ • x) v := by
    simp_rw [hd1_eq]
    have hline : HasDerivAt (fun s : ℝ => R⁻¹ • (x + s • v)) (R⁻¹ • v) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add x
      exact h1.const_smul R⁻¹
    have hd1_cd : ContDiff ℝ 1 (fun z => fderiv ℝ cutoffBump z v) := contDiff_one_fderiv_apply hχ_cd v
    have hfd2 : HasFDerivAt (fun z : R3 => fderiv ℝ cutoffBump z v)
        (fderiv ℝ (fun z => fderiv ℝ cutoffBump z v) (R⁻¹ • x))
        (R⁻¹ • (x + (0 : ℝ) • v)) := by
      rw [zero_smul, add_zero]
      exact (hd1_cd.differentiable (by simp) _).hasFDerivAt
    have hcomp := (hfd2.comp_hasDerivAt 0 hline).const_mul R⁻¹
    have hval : R⁻¹ * (fderiv ℝ (fun z => fderiv ℝ cutoffBump z v) (R⁻¹ • x) (R⁻¹ • v)) =
        R⁻¹ * R⁻¹ * fderiv ℝ (fun z => fderiv ℝ cutoffBump z v) (R⁻¹ • x) v := by
      rw [map_smul, smul_eq_mul]; ring
    rw [← hval]
    exact hcomp.deriv
  refine ⟨fun hor => cutoffFun_deriv_eq_zero_of_not_annulus hR j hor, ?_, ?_⟩
  · rw [hd1_eq x, abs_mul, abs_inv, abs_of_pos hR, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right ((hM1 j _).trans (hM1_le j)) hR.le
  · rw [hd2_eq, abs_mul, abs_mul, abs_inv, abs_of_pos hR, ← sq, inv_pow, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right ((hM2 j _).trans (hM2_le j)) (sq_nonneg R)

/- `L²` representations of `s.u t` and `‖s.u t‖^4 * s.u t` for a `LocalSchwartzSolution` -/

lemma continuous_schrodSchwartz_x (ψ : SchwartzMap R3 ℂ) (τ : ℝ) :
    Continuous (schrodSchwartz ψ τ) := by
  have h : schrodSchwartz ψ τ = Function.uncurry (schrodSchwartz ψ) ∘ Prod.mk τ := rfl
  rw [h]
  exact (continuous_schrodSchwartz ψ).comp (Continuous.prodMk_right τ)

lemma continuous_schrodSchwartzD1_x (ψ : SchwartzMap R3 ℂ) (j : Fin 3) (τ : ℝ) :
    Continuous (schrodSchwartzD1 ψ j τ) := by
  have h : schrodSchwartzD1 ψ j τ = Function.uncurry (schrodSchwartzD1 ψ j) ∘ Prod.mk τ := rfl
  rw [h]
  exact (continuous_schrodSchwartzD1 ψ j).comp (Continuous.prodMk_right τ)

lemma continuous_schrodSchwartzDt_x (ψ : SchwartzMap R3 ℂ) (τ : ℝ) :
    Continuous (schrodSchwartzDt ψ τ) := by
  have h : schrodSchwartzDt ψ τ = Function.uncurry (schrodSchwartzDt ψ) ∘ Prod.mk τ := rfl
  rw [h]
  exact (continuous_schrodSchwartzDt ψ).comp (Continuous.prodMk_right τ)

noncomputable def cutoffD1 (R : ℝ) (j : Fin 3) (x : R3) : ℝ :=
  deriv (fun a : ℝ => cutoffFun R (x + a • EuclideanSpace.single j (1 : ℝ))) 0

noncomputable def cutoffD2 (R : ℝ) (j : Fin 3) (x : R3) : ℝ :=
  deriv (fun a : ℝ => cutoffD1 R j (x + a • EuclideanSpace.single j (1 : ℝ))) 0

lemma cutoffD1_eq_fderiv (R : ℝ) (j : Fin 3) (x : R3) :
    cutoffD1 R j x = fderiv ℝ (cutoffFun R) x (EuclideanSpace.single j (1 : ℝ)) := by
  set v : R3 := EuclideanSpace.single j (1 : ℝ)
  have hline : HasDerivAt (fun a : ℝ => x + a • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add x
  have hfd : HasFDerivAt (cutoffFun R) (fderiv ℝ (cutoffFun R) x) (x + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]; exact ((contDiff_cutoffFun R).differentiable (by norm_num) x).hasFDerivAt
  exact (hfd.comp_hasDerivAt 0 hline).deriv

lemma contDiff_cutoffD1 (R : ℝ) (j : Fin 3) : ContDiff ℝ 1 (cutoffD1 R j) := by
  have heq : cutoffD1 R j = fun x => fderiv ℝ (cutoffFun R) x (EuclideanSpace.single j (1 : ℝ)) :=
    funext (cutoffD1_eq_fderiv R j)
  rw [heq]
  exact contDiff_one_fderiv_apply (contDiff_cutoffFun R) _

lemma continuous_cutoffD1 (R : ℝ) (j : Fin 3) : Continuous (cutoffD1 R j) :=
  (contDiff_cutoffD1 R j).continuous

lemma cutoffD2_eq_fderiv (R : ℝ) (j : Fin 3) (x : R3) :
    cutoffD2 R j x = fderiv ℝ (cutoffD1 R j) x (EuclideanSpace.single j (1 : ℝ)) := by
  set v : R3 := EuclideanSpace.single j (1 : ℝ)
  have hline : HasDerivAt (fun a : ℝ => x + a • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add x
  have hfd : HasFDerivAt (cutoffD1 R j) (fderiv ℝ (cutoffD1 R j) x) (x + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]; exact ((contDiff_cutoffD1 R j).differentiable (by simp) x).hasFDerivAt
  exact (hfd.comp_hasDerivAt 0 hline).deriv

lemma continuous_cutoffD2 (R : ℝ) (j : Fin 3) : Continuous (cutoffD2 R j) := by
  have heq : cutoffD2 R j = fun x => fderiv ℝ (cutoffD1 R j) x (EuclideanSpace.single j (1 : ℝ)) :=
    funext (cutoffD2_eq_fderiv R j)
  rw [heq]
  exact ((contDiff_cutoffD1 R j).continuous_fderiv (by simp)).clm_apply continuous_const

lemma continuousOn_integral_compactSupp {a b R : ℝ} (_hR : 0 < R) {H : ℝ → R3 → ℂ}
    (hH_cont : ContinuousOn (Function.uncurry H) (Icc a b ×ˢ univ))
    (hH_supp : ∀ τ ∈ Icc a b, ∀ x : R3, 2 * R < ‖x‖ → H τ x = 0) :
    ContinuousOn (fun τ => ∫ x : R3, H τ x) (Icc a b) := by
  have hcomp : IsCompact (Icc a b ×ˢ Metric.closedBall (0 : R3) (2 * R)) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn
    (hH_cont.mono (Set.prod_mono_right (Set.subset_univ _)))
  set B0 := max B 0
  have hball_int : Integrable ((Metric.closedBall (0 : R3) (2 * R)).indicator (fun _ => B0)) volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (hs := measure_closedBall_lt_top.ne))
  intro τ₀ hτ₀
  refine tendsto_integral_filter_of_dominated_convergence
    ((Metric.closedBall (0 : R3) (2 * R)).indicator (fun _ => B0))
    (eventually_nhdsWithin_of_forall fun τ hτ => by
      have hc : Continuous (H τ) := continuousOn_univ.mp
        (hH_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun x _ => ⟨hτ, Set.mem_univ x⟩))
      exact hc.aestronglyMeasurable)
    (eventually_nhdsWithin_of_forall fun τ hτ => Eventually.of_forall fun x => by
      by_cases hx : x ∈ Metric.closedBall (0 : R3) (2 * R)
      · rw [Set.indicator_of_mem hx]
        exact (hB (τ, x) ⟨hτ, hx⟩).trans (le_max_left _ _)
      · rw [Set.indicator_of_notMem hx]
        have hgt : 2 * R < ‖x‖ := by
          simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hx
        rw [hH_supp τ hτ x hgt, norm_zero])
    hball_int
    (Eventually.of_forall fun x => by
      have hc : ContinuousOn (fun τ => H τ x) (Icc a b) :=
        hH_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun τ hτ => ⟨hτ, Set.mem_univ x⟩)
      exact (hc τ₀ hτ₀).tendsto)

lemma annulus_holder_bound {R : ℝ} (hR : 0 < R) {g u : R3 → ℂ}
    (hg_m : AEStronglyMeasurable g volume) (hu_m : AEStronglyMeasurable u volume)
    (hu_int : Integrable (fun x : R3 => ‖u x‖ ^ 6) volume) :
    ∫⁻ x in {x : R3 | R ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * R}, ENNReal.ofReal (‖g x‖ * ‖u x‖) ≤
      (∫⁻ x in {x : R3 | R ≤ ‖x‖}, ENNReal.ofReal (‖g x‖ ^ 2)) ^ (1 / 2 : ℝ) *
      ENNReal.ofReal ((∫ x : R3, ‖u x‖ ^ 6) ^ (1 / 6 : ℝ)) *
      ENNReal.ofReal (2 * R) * (volume (Metric.ball (0 : R3) 1)) ^ (1 / 3 : ℝ) := by
  let A : Set R3 := {x : R3 | R ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * R}
  have hA_sub1 : A ⊆ {x : R3 | R ≤ ‖x‖} := fun _ hx => hx.1
  have hA_sub2 : A ⊆ Metric.closedBall (0 : R3) (2 * R) := fun _ hx => by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
  have hμA_le : volume A ≤ ENNReal.ofReal ((2 * R) ^ 3) * volume (Metric.ball (0 : R3) 1) := by
    refine (measure_mono hA_sub2).trans ?_
    rw [Measure.addHaar_closedBall volume (0 : R3) (by positivity), finrank_euclideanSpace_fin]
  have hcs : ∫⁻ x in A, ENNReal.ofReal (‖g x‖ * ‖u x‖) ≤
      (∫⁻ x in A, ENNReal.ofReal (‖g x‖ ^ 2)) ^ (1 / 2 : ℝ) *
      (∫⁻ x in A, ENNReal.ofReal (‖u x‖ ^ 2)) ^ (1 / 2 : ℝ) := by
    have hconj : Real.HolderConjugate 2 2 := by constructor <;> norm_num
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict A) hconj
      (hg_m.norm.aemeasurable.ennreal_ofReal.mono_measure Measure.restrict_le_self)
      (hu_m.norm.aemeasurable.ennreal_ofReal.mono_measure Measure.restrict_le_self)
    refine (lintegral_mono fun x => ?_).trans (h1.trans ?_)
    · rw [ENNReal.ofReal_mul (norm_nonneg _)]; rfl
    · refine mul_le_mul' ?_ ?_
      · refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (by norm_num)
        rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), rpow_two]
      · refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (by norm_num)
        rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), rpow_two]
  have hu2_le : ∫⁻ x in A, ENNReal.ofReal (‖u x‖ ^ 2) ≤
      (∫⁻ x in A, ENNReal.ofReal (‖u x‖ ^ 6)) ^ (1 / 3 : ℝ) * (volume A) ^ (2 / 3 : ℝ) := by
    have hconj : Real.HolderConjugate 3 (3 / 2) := by constructor <;> norm_num
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict A) hconj
      (f := fun x => ENNReal.ofReal (‖u x‖ ^ 2)) (g := fun _ => (1 : ℝ≥0∞))
      ((hu_m.norm.pow 2).aemeasurable.ennreal_ofReal.mono_measure Measure.restrict_le_self)
      aemeasurable_const
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, MeasurableSet.univ,
      Measure.restrict_apply, Set.univ_inter] at h1
    refine h1.trans ?_
    refine mul_le_mul' ?_ (by norm_num)
    refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (by norm_num)
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by rw [show (3 : ℝ) = (3 : ℕ) by norm_num, rpow_natCast]; ring_nf; exact le_rfl)
  have hu6_le : ∫⁻ x in A, ENNReal.ofReal (‖u x‖ ^ 6) ≤ ENNReal.ofReal (∫ x : R3, ‖u x‖ ^ 6) := by
    rw [ofReal_integral_eq_lintegral_ofReal hu_int (Eventually.of_forall fun _ => by positivity)]
    exact setLIntegral_le_lintegral A _
  have hu2_half : (∫⁻ x in A, ENNReal.ofReal (‖u x‖ ^ 2)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal ((∫ x : R3, ‖u x‖ ^ 6) ^ (1 / 6 : ℝ)) *
      ENNReal.ofReal (2 * R) * (volume (Metric.ball (0 : R3) 1)) ^ (1 / 3 : ℝ) := by
    have hstep1 := ENNReal.rpow_le_rpow hu2_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show (1 / 3 : ℝ) * (1 / 2) = 1 / 6 by norm_num,
      show (2 / 3 : ℝ) * (1 / 2) = 1 / 3 by norm_num] at hstep1
    refine hstep1.trans ?_
    have h1 : (∫⁻ x in A, ENNReal.ofReal (‖u x‖ ^ 6)) ^ (1 / 6 : ℝ) ≤
        ENNReal.ofReal ((∫ x : R3, ‖u x‖ ^ 6) ^ (1 / 6 : ℝ)) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by norm_num)]
      exact ENNReal.rpow_le_rpow hu6_le (by norm_num)
    have h2 : (volume A) ^ (1 / 3 : ℝ) ≤
        ENNReal.ofReal (2 * R) * (volume (Metric.ball (0 : R3) 1)) ^ (1 / 3 : ℝ) := by
      refine (ENNReal.rpow_le_rpow hμA_le (by norm_num : (0 : ℝ) ≤ 1 / 3)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ← rpow_natCast (2 * R) 3, ← rpow_mul (by positivity),
        show (3 : ℕ) * (1 / 3 : ℝ) = 1 by norm_num, rpow_one]
    rw [mul_assoc]
    exact mul_le_mul' h1 h2
  have hg_le : (∫⁻ x in A, ENNReal.ofReal (‖g x‖ ^ 2)) ^ (1 / 2 : ℝ) ≤
      (∫⁻ x in {x : R3 | R ≤ ‖x‖}, ENNReal.ofReal (‖g x‖ ^ 2)) ^ (1 / 2 : ℝ) :=
    ENNReal.rpow_le_rpow (lintegral_mono_set hA_sub1) (by norm_num)
  calc ∫⁻ x in A, ENNReal.ofReal (‖g x‖ * ‖u x‖)
      ≤ (∫⁻ x in A, ENNReal.ofReal (‖g x‖ ^ 2)) ^ (1 / 2 : ℝ) *
          (∫⁻ x in A, ENNReal.ofReal (‖u x‖ ^ 2)) ^ (1 / 2 : ℝ) := hcs
    _ ≤ (∫⁻ x in {x : R3 | R ≤ ‖x‖}, ENNReal.ofReal (‖g x‖ ^ 2)) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal ((∫ x : R3, ‖u x‖ ^ 6) ^ (1 / 6 : ℝ)) *
            ENNReal.ofReal (2 * R) * (volume (Metric.ball (0 : R3) 1)) ^ (1 / 3 : ℝ)) :=
          mul_le_mul' hg_le hu2_half
    _ = (∫⁻ x in {x : R3 | R ≤ ‖x‖}, ENNReal.ofReal (‖g x‖ ^ 2)) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal ((∫ x : R3, ‖u x‖ ^ 6) ^ (1 / 6 : ℝ)) *
          ENNReal.ofReal (2 * R) * (volume (Metric.ball (0 : R3) 1)) ^ (1 / 3 : ℝ) := by ring

end WeakDuhMin

section TranslateSec
open scoped FourierTransform InnerProductSpace Topology
lemma continuousOn_schrodL2_comp {s : Set ℝ} {P : ℝ → L2R3} (hP : ContinuousOn P s) :
    ContinuousOn (fun τ => schrodL2 τ (P τ)) s := by
  change ContinuousOn ((fun p : ℝ × L2R3 => schrodL2 p.1 p.2) ∘ fun τ => (τ, P τ)) s
  exact continuous_schrodL2_uncurry.comp_continuousOn (continuousOn_id.prodMk hP)

/- Translation and difference quotient operators on `L²(ℝ³)` -/

noncomputable def translateL2 (v : R3) : L2R3 →ₗᵢ[ℂ] L2R3 where
  toFun := Lp.compMeasurePreserving (· + v) (measurePreserving_add_right volume v)
  map_add' f g := (Lp.compMeasurePreserving (· + v) (measurePreserving_add_right volume v)).map_add f g
  map_smul' c f := by
    apply Lp.ext
    have h1 := Lp.coeFn_compMeasurePreserving (c • f) (measurePreserving_add_right volume v)
    have h2 := Lp.coeFn_smul c (Lp.compMeasurePreserving (· + v) (measurePreserving_add_right volume v) f)
    have h3 := (measurePreserving_add_right volume v).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c f)
    have h4 := Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume v)
    filter_upwards [h1, h2, h3, h4] with x ha hb hc hd
    rw [RingHom.id_apply, ha, hb, Function.comp_apply, Pi.smul_apply, hd]
    exact hc
  norm_map' f := Lp.norm_compMeasurePreserving f (measurePreserving_add_right volume v)

lemma translateL2_coeFn (v : R3) (f : L2R3) :
    ((translateL2 v f : L2R3) : R3 → ℂ) =ᵐ[volume] fun x => (f : R3 → ℂ) (x + v) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume v)

lemma translateL2_ae_eq_of_ae_eq (v : R3) {f : L2R3} {g : R3 → ℂ}
    (hfg : (f : R3 → ℂ) =ᵐ[volume] g) :
    ((translateL2 v f : L2R3) : R3 → ℂ) =ᵐ[volume] fun x => g (x + v) := by
  have h1 := translateL2_coeFn v f
  have h2 := (measurePreserving_add_right volume v).quasiMeasurePreserving.ae_eq_comp hfg
  filter_upwards [h1, h2] with x ha hb
  rw [ha]; exact hb

lemma translateL2_comm_schrodL2 (v : R3) (t : ℝ) (f : L2R3) :
    translateL2 v (schrodL2 t f) = schrodL2 t (translateL2 v f) := by
  have hon_schwartz : ∀ ψ : SchwartzMap R3 ℂ,
      translateL2 v (schrodL2 t (ψ.toLp 2 volume)) = schrodL2 t (translateL2 v (ψ.toLp 2 volume)) := by
    intro ψ
    let Fψ : SchwartzMap R3 ℂ := 𝓕 ψ
    let g : R3 → ℂ := fun x => (ψ : R3 → ℂ) (x + v)
    have hg1 : Integrable g volume :=
      (measurePreserving_add_right volume v).integrable_comp_of_integrable ψ.integrable
    have hg2 : MemLp g 2 volume :=
      (ψ.memLp 2 volume).comp_measurePreserving (measurePreserving_add_right volume v)
    have htr_eq : translateL2 v (ψ.toLp 2 volume) = hg2.toLp g := by
      apply Lp.ext
      filter_upwards [translateL2_ae_eq_of_ae_eq v (SchwartzMap.coeFn_toLp ψ 2 volume), hg2.coeFn_toLp] with x h1 h2
      rw [h1, h2]
    have hFg_eq : ∀ ξ : R3, 𝓕 g ξ = Real.fourierChar ⟪v, ξ⟫_ℝ • (Fψ : R3 → ℂ) ξ := fun ξ => by
      rw [Real.fourier_eq]
      have hshift : ∫ x : R3, Real.fourierChar (-⟪x, ξ⟫_ℝ) • (ψ : R3 → ℂ) (x + v) =
          ∫ y : R3, Real.fourierChar (-⟪y - v, ξ⟫_ℝ) • (ψ : R3 → ℂ) y := by
        have h := integral_add_right_eq_self (μ := (volume : Measure R3))
          (fun y : R3 => Real.fourierChar (-⟪y - v, ξ⟫_ℝ) • (ψ : R3 → ℂ) y) v
        rw [← h]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [add_sub_cancel_right]
      rw [hshift]
      have hfactor : ∀ y : R3, Real.fourierChar (-⟪y - v, ξ⟫_ℝ) • (ψ : R3 → ℂ) y =
          (Real.fourierChar ⟪v, ξ⟫_ℝ : ℂ) * (Real.fourierChar (-⟪y, ξ⟫_ℝ) • (ψ : R3 → ℂ) y) := fun y => by
        rw [inner_sub_left, neg_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, mul_smul, Circle.smul_def, smul_eq_mul]
      simp_rw [hfactor]
      rw [integral_const_mul, Circle.smul_def, smul_eq_mul]
      exact congrArg ((Real.fourierChar ⟪v, ξ⟫_ℝ : ℂ) * ·) (Real.fourier_eq (ψ : R3 → ℂ) ξ).symm
    let hξ : R3 → ℂ := fun ξ => schrodMult t ξ * (Real.fourierChar ⟪v, ξ⟫_ℝ • (Fψ : R3 → ℂ) ξ)
    have hhξ1 : Integrable hξ volume := by
      refine Fψ.integrable.norm.mono' ?_ (Eventually.of_forall fun ξ => ?_)
      · exact ((continuous_schrodMult t).mul
          ((Real.continuous_fourierChar.comp (continuous_const.inner continuous_id)).smul Fψ.continuous)).aestronglyMeasurable
      · dsimp only [hξ]; simp [Circle.smul_def, norm_schrodMult, norm_fourierChar_coe]
    have hhξ2 : MemLp hξ 2 volume := by
      refine (Fψ.memLp 2 volume).mono ?_ (Eventually.of_forall fun ξ => ?_)
      · exact ((continuous_schrodMult t).mul
          ((Real.continuous_fourierChar.comp (continuous_const.inner continuous_id)).smul Fψ.continuous)).aestronglyMeasurable
      · dsimp only [hξ]; simp [Circle.smul_def, norm_schrodMult, norm_fourierChar_coe]
    have hmult_eq : schrodMultL2 t (Lp.fourierTransformₗᵢ R3 ℂ (translateL2 v (ψ.toLp 2 volume))) =
        hhξ2.toLp hξ := by
      apply Lp.ext
      rw [htr_eq]
      filter_upwards [schrodMultL2_coeFn t (Lp.fourierTransformₗᵢ R3 ℂ (hg2.toLp g)),
        fourierL2_eq_ae_fourier hg1 hg2, hhξ2.coeFn_toLp] with ξ h1 h2 h3
      rw [h1, h2, hFg_eq ξ, h3]
    apply Lp.ext
    have hleft : ((translateL2 v (schrodL2 t (ψ.toLp 2 volume)) : L2R3) : R3 → ℂ) =ᵐ[volume]
        fun x => schrodSchwartz ψ t (x + v) :=
      translateL2_ae_eq_of_ae_eq v (schrodSchwartz_ae_eq ψ t)
    have hright : ((schrodL2 t (translateL2 v (ψ.toLp 2 volume)) : L2R3) : R3 → ℂ) =ᵐ[volume]
        fun x => schrodSchwartz ψ t (x + v) := by
      have h1 : schrodL2 t (translateL2 v (ψ.toLp 2 volume)) =
          (Lp.fourierTransformₗᵢ R3 ℂ).symm (hhξ2.toLp hξ) := by
        show (Lp.fourierTransformₗᵢ R3 ℂ).symm
          (schrodMultL2 t (Lp.fourierTransformₗᵢ R3 ℂ (translateL2 v (ψ.toLp 2 volume)))) = _
        rw [hmult_eq]
      rw [h1]
      refine (fourierInvL2_eq_ae_fourierInv hhξ1 hhξ2).trans (Eventually.of_forall fun x => ?_)
      rw [Real.fourierInv_eq]
      unfold schrodSchwartz
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only [hξ]
      have hchar : Real.fourierChar ⟪ξ, x + v⟫_ℝ = Real.fourierChar ⟪x, ξ⟫_ℝ * Real.fourierChar ⟪v, ξ⟫_ℝ := by
        rw [inner_add_right, real_inner_comm ξ x, real_inner_comm ξ v, AddChar.map_add_eq_mul]
      rw [hchar, real_inner_comm ξ x]
      simp only [Circle.smul_def, smul_eq_mul, Circle.coe_mul, Fψ]
      ring
    filter_upwards [hleft, hright] with x h1 h2
    rw [h1, h2]
  have hdense : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure R3)) :=
    SchwartzMap.denseRange_toLpCLM (by norm_num)
  exact congrFun (hdense.equalizer
    ((translateL2 v).continuous.comp (schrodL2 t).continuous)
    ((schrodL2 t).continuous.comp (translateL2 v).continuous)
    (funext hon_schwartz)) f

end TranslateSec

/- ### Generalized Weak Duhamel Engine (works for `s.u`, `u0`, `Δ_h w`, `D_{j, h} u`) -/

section GeneralizedDuhamel

open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace
open scoped ENNReal InnerProductSpace Laplacian ContDiff Topology

open Classical in
noncomputable def toL2 (f : R3 → ℂ) : L2R3 :=
  if h : MemLp f 2 volume then h.toLp f else 0

lemma toL2_coeFn {f : R3 → ℂ} (hf : MemLp f 2 volume) : (toL2 f : R3 → ℂ) =ᵐ[volume] f := by
  simp only [toL2, dif_pos hf]; exact hf.coeFn_toLp

lemma toL2_sub {f g : R3 → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    toL2 (fun x => f x - g x) = toL2 f - toL2 g := by
  ext1
  have hsub : MemLp (fun x => f x - g x) 2 volume := hf.sub hg
  filter_upwards [toL2_coeFn hsub, Lp.coeFn_sub (toL2 f) (toL2 g), toL2_coeFn hf, toL2_coeFn hg]
    with x h1 h2 h3 h4
  rw [h1, h2, Pi.sub_apply, h3, h4]

lemma toL2_translate (v : R3) {f : R3 → ℂ} (hf : MemLp f 2 volume) :
    toL2 (fun x => f (x + v)) = translateL2 v (toL2 f) := by
  ext1
  have htr : MemLp (fun x => f (x + v)) 2 volume := by
    exact hf.comp_measurePreserving (measurePreserving_add_right volume v)
  filter_upwards [toL2_coeFn htr, translateL2_ae_eq_of_ae_eq v (toL2_coeFn hf)] with x h1 h2
  rw [h1, h2]

noncomputable def duhamelF_g (u : ℝ → R3 → ℂ) (ψ : SchwartzMap R3 ℂ) (t R σ : ℝ) : ℂ :=
  ∫ x : R3, (cutoffFun R x : ℂ) * starRingEnd ℂ (schrodSchwartz ψ (σ - t) x) * u σ x

noncomputable def duhamelErr_g (u : ℝ → R3 → ℂ) (ψ : SchwartzMap R3 ℂ) (t R σ : ℝ) : ℂ :=
  ∑ j : Fin 3, ∫ x : R3,
    ((cutoffD2 R j x : ℂ) * starRingEnd ℂ (schrodSchwartz ψ (σ - t) x) +
      2 * (cutoffD1 R j x : ℂ) * starRingEnd ℂ (schrodSchwartzD1 ψ j (σ - t) x)) * u σ x

noncomputable def duhamelSrc_g (F_src : ℝ → R3 → ℂ) (ψ : SchwartzMap R3 ℂ) (t R σ : ℝ) : ℂ :=
  ∫ x : R3, (cutoffFun R x : ℂ) * starRingEnd ℂ (schrodSchwartz ψ (σ - t) x) * F_src σ x

lemma continuousOn_duhamelF_g {a b : ℝ} {u : ℝ → R3 → ℂ}
    (hcont : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ univ))
    (ψ : SchwartzMap R3 ℂ) (t : ℝ) {R : ℝ} (hR : 0 < R) :
    ContinuousOn (duhamelF_g u ψ t R) (Icc a b) := by
  have hφ : Continuous (fun p : ℝ × R3 => schrodSchwartz ψ (p.1 - t) p.2) :=
    (continuous_schrodSchwartz ψ).comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)
  refine continuousOn_integral_compactSupp hR
    (H := fun σ x => (cutoffFun R x : ℂ) * starRingEnd ℂ (schrodSchwartz ψ (σ - t) x) * u σ x) ?_ ?_
  · exact (((Complex.continuous_ofReal.comp ((contDiff_cutoffFun R).continuous.comp continuous_snd)).mul
      (Complex.continuous_conj.comp hφ)).continuousOn).mul hcont
  · intro σ _ x hx; rw [cutoffFun_eq_zero_of_le_norm hR hx.le, Complex.ofReal_zero, zero_mul, zero_mul]

lemma continuousOn_duhamelSrc_g {a b : ℝ} {F_src : ℝ → R3 → ℂ}
    (hcont : ContinuousOn (Function.uncurry F_src) (Icc a b ×ˢ univ))
    (ψ : SchwartzMap R3 ℂ) (t : ℝ) {R : ℝ} (hR : 0 < R) :
    ContinuousOn (duhamelSrc_g F_src ψ t R) (Icc a b) :=
  continuousOn_duhamelF_g hcont ψ t hR

lemma continuousOn_duhamelErr_g {a b : ℝ} {u : ℝ → R3 → ℂ}
    (hcont : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ univ))
    (ψ : SchwartzMap R3 ℂ) (t : ℝ) {R : ℝ} (hR : 0 < R) :
    ContinuousOn (duhamelErr_g u ψ t R) (Icc a b) := by
  have hφ : Continuous (fun p : ℝ × R3 => schrodSchwartz ψ (p.1 - t) p.2) :=
    (continuous_schrodSchwartz ψ).comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)
  refine continuousOn_finsetSum _ fun j _ => ?_
  have hD1 : Continuous (fun p : ℝ × R3 => schrodSchwartzD1 ψ j (p.1 - t) p.2) :=
    (continuous_schrodSchwartzD1 ψ j).comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)
  refine continuousOn_integral_compactSupp hR
    (H := fun σ x => ((cutoffD2 R j x : ℂ) * starRingEnd ℂ (schrodSchwartz ψ (σ - t) x) +
      2 * (cutoffD1 R j x : ℂ) * starRingEnd ℂ (schrodSchwartzD1 ψ j (σ - t) x)) * u σ x) ?_ ?_
  · exact ((((Complex.continuous_ofReal.comp ((continuous_cutoffD2 R j).comp continuous_snd)).mul
      (Complex.continuous_conj.comp hφ)).add
      ((continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_cutoffD1 R j).comp continuous_snd))).mul
        (Complex.continuous_conj.comp hD1))).continuousOn).mul hcont
  · intro σ _ x hx
    have h0 := cutoffFun_deriv_eq_zero_of_not_annulus hR j (Or.inr hx)
    change cutoffD1 R j x = 0 ∧ cutoffD2 R j x = 0 at h0
    rw [h0.1, h0.2]; simp

lemma duhamel_cutoff_deriv_step1_g {a b : ℝ} {u : ℝ → R3 → ℂ} (hsmooth : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc a b ×ˢ univ)) (hsch : ∀ τ ∈ Icc a b, ∃ f : SchwartzMap R3 ℂ, u τ = f)
    (ψ : SchwartzMap R3 ℂ) (t : ℝ) {R : ℝ} (hR : 0 < R) {τ : ℝ} (hτ : τ ∈ Ioo a b) :
    HasDerivAt (duhamelF_g u ψ t R)
      (∫ x : R3, (cutoffFun R x : ℂ) *
        (starRingEnd ℂ (schrodSchwartzDt ψ (τ - t) x) * u τ x +
          starRingEnd ℂ (schrodSchwartz ψ (τ - t) x) * deriv (u · x) τ)) τ := by
  have hτ_icc : τ ∈ Icc a b := Ioo_subset_Icc_self hτ
  set ε : ℝ := min (τ - a) (b - τ) / 2
  have hε_pos : 0 < ε := by
    dsimp only [ε]; have h1 : 0 < τ - a := by linarith [hτ.1]
    have h2 : 0 < b - τ := by linarith [hτ.2]
    linarith [lt_min h1 h2]
  have hIcc_sub_Ioo : Icc (τ - ε) (τ + ε) ⊆ Ioo a b := fun σ hσ => by
    have h1 : ε ≤ (τ - a) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have h2 : ε ≤ (b - τ) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    exact ⟨by linarith [hσ.1, hτ.1], by linarith [hσ.2, hτ.2]⟩
  have hball_sub_Icc : Metric.ball τ ε ⊆ Icc (τ - ε) (τ + ε) := fun σ hσ => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hσ
    exact ⟨by linarith, by linarith⟩
  have hopen_prod : IsOpen (Ioo a b ×ˢ (Set.univ : Set R3)) := isOpen_Ioo.prod isOpen_univ
  have hu_cd_open : ContDiffOn ℝ 2 (Function.uncurry u) (Ioo a b ×ˢ univ) :=
    (hsmooth.of_le (WithTop.coe_le_coe.mpr le_top)).mono (Set.prod_mono_left Ioo_subset_Icc_self)
  have hu_fd_cont : ContinuousOn (fun p : ℝ × R3 => fderiv ℝ (Function.uncurry u) p (1, 0))
      (Ioo a b ×ˢ univ) := by
    have hcd1 : ContDiffOn ℝ 1 (Function.uncurry u) (Ioo a b ×ˢ univ) := hu_cd_open.of_le (by norm_num)
    have h1 : ContinuousOn (fderiv ℝ (Function.uncurry u)) (Ioo a b ×ˢ univ) :=
      (hcd1.continuousOn_fderivWithin hopen_prod.uniqueDiffOn (by simp)).congr fun p hp =>
        (fderivWithin_of_isOpen hopen_prod hp).symm
    exact h1.clm_apply continuousOn_const
  have hu_hasDeriv : ∀ σ ∈ Ioo a b, ∀ x : R3,
      HasDerivAt (fun r : ℝ => u r x) (fderiv ℝ (Function.uncurry u) (σ, x) (1, 0)) σ := fun σ hσ x => by
    have hdiff : DifferentiableAt ℝ (Function.uncurry u) (σ, x) :=
      (hu_cd_open.differentiableOn (by norm_num)).differentiableAt
        (hopen_prod.mem_nhds ⟨hσ, Set.mem_univ x⟩)
    exact hdiff.hasFDerivAt.comp_hasDerivAt σ ((hasDerivAt_id σ).prodMk (hasDerivAt_const σ x))
  let K : Set (ℝ × R3) := Icc (τ - ε) (τ + ε) ×ˢ Metric.closedBall (0 : R3) (2 * R)
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hK_sub : K ⊆ Ioo a b ×ˢ univ := Set.prod_mono hIcc_sub_Ioo (Set.subset_univ _)
  obtain ⟨Bu, hBu⟩ := hK_comp.exists_bound_of_continuousOn (hu_cd_open.continuousOn.mono hK_sub)
  obtain ⟨But, hBut⟩ := hK_comp.exists_bound_of_continuousOn (hu_fd_cont.mono hK_sub)
  have hφ_cont : Continuous (fun p : ℝ × R3 => schrodSchwartz ψ (p.1 - t) p.2) :=
    (continuous_schrodSchwartz ψ).comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)
  have hφt_cont : Continuous (fun p : ℝ × R3 => schrodSchwartzDt ψ (p.1 - t) p.2) :=
    (continuous_schrodSchwartzDt ψ).comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)
  obtain ⟨Bφ, hBφ⟩ := hK_comp.exists_bound_of_continuousOn hφ_cont.continuousOn
  obtain ⟨Bφt, hBφt⟩ := hK_comp.exists_bound_of_continuousOn hφt_cont.continuousOn
  set M0 : ℝ := max Bφt 0 * max Bu 0 + max Bφ 0 * max But 0
  have hdom_int : Integrable ((Metric.closedBall (0 : R3) (2 * R)).indicator (fun _ => M0)) volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (hs := measure_closedBall_lt_top.ne))
  have hdiff_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := τ)
    (s := Metric.ball τ ε) (Metric.ball_mem_nhds τ hε_pos)
    (F := fun σ x => (cutoffFun R x : ℂ) * starRingEnd ℂ (schrodSchwartz ψ (σ - t) x) * u σ x)
    (F' := fun σ x => (cutoffFun R x : ℂ) *
      (starRingEnd ℂ (schrodSchwartzDt ψ (σ - t) x) * u σ x +
        starRingEnd ℂ (schrodSchwartz ψ (σ - t) x) * fderiv ℝ (Function.uncurry u) (σ, x) (1, 0)))
    (bound := (Metric.closedBall (0 : R3) (2 * R)).indicator (fun _ => M0))
    (Filter.eventually_of_mem (Metric.ball_mem_nhds τ hε_pos) fun σ hσ => by
      have hσ_icc : σ ∈ Icc a b := Ioo_subset_Icc_self (hIcc_sub_Ioo (hball_sub_Icc hσ))
      obtain ⟨f, hf⟩ := hsch σ hσ_icc; rw [hf]
      have h1 : Continuous (schrodSchwartz ψ (σ - t)) := continuous_schrodSchwartz_x ψ (σ - t)
      exact (((Complex.continuous_ofReal.comp (contDiff_cutoffFun R).continuous).mul
        (Complex.continuous_conj.comp h1)).mul f.continuous).aestronglyMeasurable)
    (by
      obtain ⟨f, hf⟩ := hsch τ hτ_icc; rw [hf]
      have h1 : Continuous (schrodSchwartz ψ (τ - t)) := continuous_schrodSchwartz_x ψ (τ - t)
      exact (((Complex.continuous_ofReal.comp (contDiff_cutoffFun R).continuous).mul
        (Complex.continuous_conj.comp h1)).mul f.continuous).integrable_of_hasCompactSupport
        ((((hasCompactSupport_cutoffFun hR).comp_left Complex.ofReal_zero).mul_right).mul_right))
    (by
      have h1 : Continuous (schrodSchwartz ψ (τ - t)) := continuous_schrodSchwartz_x ψ (τ - t)
      have h2 : Continuous (schrodSchwartzDt ψ (τ - t)) := continuous_schrodSchwartzDt_x ψ (τ - t)
      have h3 : Continuous (fun x => u τ x) := by
        obtain ⟨f, hf⟩ := hsch τ hτ_icc; rw [hf]; exact f.continuous
      have h4 : Continuous (fun x => fderiv ℝ (Function.uncurry u) (τ, x) (1, 0)) :=
        continuous_iff_continuousAt.mpr fun x =>
          (hu_fd_cont.continuousAt (hopen_prod.mem_nhds ⟨hτ, Set.mem_univ x⟩)).comp
            (continuous_const.prodMk continuous_id).continuousAt
      exact ((Complex.continuous_ofReal.comp (contDiff_cutoffFun R).continuous).mul
        (((Complex.continuous_conj.comp h2).mul h3).add ((Complex.continuous_conj.comp h1).mul h4))).aestronglyMeasurable)
    (Eventually.of_forall fun x σ hσ => by
      by_cases hx : x ∈ Metric.closedBall (0 : R3) (2 * R)
      · rw [Set.indicator_of_mem hx]
        have hpK : (σ, x) ∈ K := ⟨hball_sub_Icc hσ, hx⟩
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cutoffFun_nonneg R x)]
        refine (mul_le_of_le_one_left (norm_nonneg _) (cutoffFun_le_one R x)).trans ((norm_add_le _ _).trans ?_)
        rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
        exact add_le_add
          (mul_le_mul ((hBφt (σ, x) hpK).trans (le_max_left _ _)) ((hBu (σ, x) hpK).trans (le_max_left _ _))
            (norm_nonneg _) (le_max_right _ _))
          (mul_le_mul ((hBφ (σ, x) hpK).trans (le_max_left _ _)) ((hBut (σ, x) hpK).trans (le_max_left _ _))
            (norm_nonneg _) (le_max_right _ _))
      · rw [Set.indicator_of_notMem hx]
        have hgt : 2 * R ≤ ‖x‖ := by
          have : ¬ ‖x‖ ≤ 2 * R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
          linarith
        rw [cutoffFun_eq_zero_of_le_norm hR hgt, Complex.ofReal_zero, zero_mul, norm_zero])
    hdom_int
    (Eventually.of_forall fun x σ hσ => by
      have hσ_ioo : σ ∈ Ioo a b := hIcc_sub_Ioo (hball_sub_Icc hσ)
      have hφ_der : HasDerivAt (fun r : ℝ => starRingEnd ℂ (schrodSchwartz ψ (r - t) x))
          (starRingEnd ℂ (schrodSchwartzDt ψ (σ - t) x)) σ := by
        have hsub : HasDerivAt (fun r : ℝ => r - t) 1 σ := (hasDerivAt_id σ).sub_const t
        have h1 : HasDerivAt (fun r : ℝ => schrodSchwartz ψ (r - t) x) (schrodSchwartzDt ψ (σ - t) x) σ := by
          simpa [Function.comp_def] using (hasDerivAt_schrodSchwartz_t ψ (σ - t) x).scomp σ hsub
        simpa [Function.comp_def] using Complex.conjCLE.hasFDerivAt.comp_hasDerivAt σ h1
      have hprod := (hφ_der.mul (hu_hasDeriv σ hσ_ioo x)).const_mul (cutoffFun R x : ℂ)
      exact hprod.congr_of_eventuallyEq (Eventually.of_forall fun r => by simp [Pi.mul_apply, mul_assoc]))
  have heq : (∫ x : R3, (cutoffFun R x : ℂ) *
        (starRingEnd ℂ (schrodSchwartzDt ψ (τ - t) x) * u τ x +
          starRingEnd ℂ (schrodSchwartz ψ (τ - t) x) * fderiv ℝ (Function.uncurry u) (τ, x) (1, 0))) =
      ∫ x : R3, (cutoffFun R x : ℂ) *
        (starRingEnd ℂ (schrodSchwartzDt ψ (τ - t) x) * u τ x +
          starRingEnd ℂ (schrodSchwartz ψ (τ - t) x) * deriv (u · x) τ) :=
    integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [(hu_hasDeriv τ hτ x).deriv])
  rw [← heq]
  exact hdiff_int.2

lemma duhamel_cutoff_ibp_g {a b : ℝ} {u : ℝ → R3 → ℂ} (hsmooth : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc a b ×ˢ univ)) (hsch : ∀ τ ∈ Icc a b, ∃ f : SchwartzMap R3 ℂ, u τ = f)
    (ψ : SchwartzMap R3 ℂ) (t : ℝ) {R : ℝ} (hR : 0 < R) {τ : ℝ} (hτ : τ ∈ Icc a b)
    {F_src : ℝ → R3 → ℂ} (hF_cont : ContinuousOn (Function.uncurry F_src) (Icc a b ×ˢ univ))
    (hF_eq : ∀ x : R3, Complex.I * deriv (u · x) τ + Δ (u τ) x = F_src τ x) :
    (∫ x : R3, (cutoffFun R x : ℂ) *
      (starRingEnd ℂ (schrodSchwartzDt ψ (τ - t) x) * u τ x +
        starRingEnd ℂ (schrodSchwartz ψ (τ - t) x) * deriv (u · x) τ)) =
    Complex.I * duhamelErr_g u ψ t R τ - Complex.I * duhamelSrc_g F_src ψ t R τ := by
  obtain ⟨f, hf⟩ := hsch τ hτ
  have hu_cd2 : ContDiff ℝ 2 (u τ) := by rw [hf]; exact f.smooth 2
  have hu_cont : Continuous (u τ) := hu_cd2.continuous
  let g : R3 → ℂ := fun x => (cutoffFun R x : ℂ) * starRingEnd ℂ (schrodSchwartz ψ (τ - t) x)
  have hg_cd2 : ContDiff ℝ 2 g :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_cutoffFun R)).mul
      (Complex.conjCLE.contDiff.comp (contDiff_schrodSchwartz ψ (τ - t)))
  have hg_supp : HasCompactSupport g :=
    ((hasCompactSupport_cutoffFun hR).comp_left Complex.ofReal_zero).mul_right
  have hdt_u : ∀ x : R3, deriv (u · x) τ =
      Complex.I * Δ (u τ) x - Complex.I * F_src τ x := fun x => by
    have hmul := congrArg (fun z : ℂ => -Complex.I * z) (hF_eq x)
    simp only [mul_add, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul] at hmul
    linear_combination hmul
  have hdt_φ : ∀ x : R3, starRingEnd ℂ (schrodSchwartzDt ψ (τ - t) x) =
      -Complex.I * ∑ j : Fin 3, starRingEnd ℂ (schrodSchwartzD2 ψ j (τ - t) x) := fun x => by
    rw [schrodSchwartzDt_eq_I_mul_sum_D2, map_mul, Complex.conj_I, map_sum]
  have hpt_rewrite : ∀ x : R3,
      (cutoffFun R x : ℂ) *
        (starRingEnd ℂ (schrodSchwartzDt ψ (τ - t) x) * u τ x +
          starRingEnd ℂ (schrodSchwartz ψ (τ - t) x) * deriv (u · x) τ) =
      Complex.I * (∑ j : Fin 3,
        (g x * deriv (fun a : ℝ => deriv (fun b : ℝ => u τ ((x + a • EuclideanSpace.single j (1 : ℝ)) +
            b • EuclideanSpace.single j (1 : ℝ))) 0) 0 -
          (cutoffFun R x : ℂ) * starRingEnd ℂ (schrodSchwartzD2 ψ j (τ - t) x) * u τ x)) -
      Complex.I * ((cutoffFun R x : ℂ) * starRingEnd ℂ (schrodSchwartz ψ (τ - t) x) *
        F_src τ x) := fun x => by
    rw [hdt_u x, hdt_φ x, laplacian_eq_sum_second_coord_deriv hu_cd2 x]
    have hsum_eq : (cutoffFun R x : ℂ) * (-Complex.I * ∑ j : Fin 3, starRingEnd ℂ (schrodSchwartzD2 ψ j (τ - t) x)) * u τ x +
        (cutoffFun R x : ℂ) * starRingEnd ℂ (schrodSchwartz ψ (τ - t) x) *
          (Complex.I * ∑ j : Fin 3, deriv (fun a : ℝ => deriv (fun b : ℝ => u τ ((x + a • EuclideanSpace.single j (1 : ℝ)) +
            b • EuclideanSpace.single j (1 : ℝ))) 0) 0) =
        Complex.I * ∑ j : Fin 3, (g x * deriv (fun a : ℝ => deriv (fun b : ℝ => u τ ((x + a • EuclideanSpace.single j (1 : ℝ)) +
            b • EuclideanSpace.single j (1 : ℝ))) 0) 0 -
          (cutoffFun R x : ℂ) * starRingEnd ℂ (schrodSchwartzD2 ψ j (τ - t) x) * u τ x) := by
      simp only [g, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib, mul_sub]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    linear_combination hsum_eq
  have hD2_c : ∀ j : Fin 3, Continuous (fun x => schrodSchwartzD2 ψ j (τ - t) x) := fun j => by
    let Fψ : SchwartzMap R3 ℂ := 𝓕 ψ
    have hdom : Integrable (fun ξ : R3 => (4 * π ^ 2) * (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖)) volume :=
      (Fψ.integrable_pow_mul volume 2).const_mul (4 * π ^ 2)
    refine continuous_of_dominated (bound := fun ξ => (4 * π ^ 2) * (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖)) ?_ ?_ hdom ?_
    · intro x
      have hcξ : Continuous (fun ξ : R3 => (((-(4 * π ^ 2 * (ξ j) ^ 2) : ℝ) : ℂ))) :=
        Complex.continuous_ofReal.comp ((continuous_const.mul ((PiLp.continuous_apply 2 _ j).pow 2)).neg)
      exact ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
        ((hcξ.mul (continuous_schrodMult (τ - t))).mul Fψ.continuous)).aestronglyMeasurable
    · intro x
      exact Eventually.of_forall fun ξ => by
        simp only [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe,
          norm_schrodMult, one_mul, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg]
        rw [abs_of_nonneg (by positivity), mul_assoc]
        have hle : (ξ j) ^ 2 ≤ ‖ξ‖ ^ 2 := by
          have h1 : |ξ j| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) ξ j
          nlinarith [sq_abs (ξ j), abs_nonneg (ξ j), norm_nonneg ξ]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) (by positivity)
    · exact Eventually.of_forall fun ξ =>
        (Real.continuous_fourierChar.comp (continuous_const.inner continuous_id)).smul continuous_const
  have hd2_eq : ∀ (f0 : R3 → ℂ), ContDiff ℝ 2 f0 → ∀ (j : Fin 3) (x : R3),
      deriv (fun a : ℝ => deriv (fun b : ℝ => f0 ((x + a • EuclideanSpace.single j (1 : ℝ)) +
        b • EuclideanSpace.single j (1 : ℝ))) 0) 0 =
      fderiv ℝ (fun y => fderiv ℝ f0 y (EuclideanSpace.single j (1 : ℝ))) x (EuclideanSpace.single j (1 : ℝ)) :=
    fun f0 hf0 j x => by
      set v : R3 := EuclideanSpace.single j (1 : ℝ)
      have hd1 : ∀ y : R3, deriv (fun b : ℝ => f0 (y + b • v)) 0 = fderiv ℝ f0 y v := fun y => by
        have hline : HasDerivAt (fun b : ℝ => y + b • v) v 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add y
        have hfd : HasFDerivAt f0 (fderiv ℝ f0 y) (y + (0 : ℝ) • v) := by
          rw [zero_smul, add_zero]; exact (hf0.differentiable (by norm_num) y).hasFDerivAt
        exact (hfd.comp_hasDerivAt 0 hline).deriv
      simp_rw [hd1]
      have hline : HasDerivAt (fun a : ℝ => x + a • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add x
      have hcd1 := contDiff_one_fderiv_apply hf0 v
      have hfd : HasFDerivAt (fun y => fderiv ℝ f0 y v) (fderiv ℝ (fun y => fderiv ℝ f0 y v) x) (x + (0 : ℝ) • v) := by
        rw [zero_smul, add_zero]; exact (hcd1.differentiable (by simp) x).hasFDerivAt
      exact (hfd.comp_hasDerivAt 0 hline).deriv
  have hint_A : ∀ j : Fin 3, Integrable (fun x : R3 =>
      g x * deriv (fun a : ℝ => deriv (fun b : ℝ => u τ ((x + a • EuclideanSpace.single j (1 : ℝ)) +
        b • EuclideanSpace.single j (1 : ℝ))) 0) 0) volume := fun j => by
    simp_rw [hd2_eq (u τ) hu_cd2 j]
    exact (hg_cd2.continuous.mul (((contDiff_one_fderiv_apply hu_cd2 _).continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hg_supp.mul_right
  have hint_B : ∀ j : Fin 3, Integrable (fun x : R3 =>
      (cutoffFun R x : ℂ) * starRingEnd ℂ (schrodSchwartzD2 ψ j (τ - t) x) * u τ x) volume := fun j =>
    (((Complex.continuous_ofReal.comp (contDiff_cutoffFun R).continuous).mul
      (Complex.continuous_conj.comp (hD2_c j))).mul hu_cont).integrable_of_hasCompactSupport
        ((((hasCompactSupport_cutoffFun hR).comp_left Complex.ofReal_zero).mul_right).mul_right)
  have hF_c : Continuous (F_src τ) := by
    have h1 : ContinuousOn (fun x : R3 => Function.uncurry F_src (τ, x)) Set.univ :=
      hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun x _ => ⟨hτ, Set.mem_univ x⟩)
    simpa [continuousOn_univ] using h1
  have hint_N : Integrable (fun x : R3 =>
      (cutoffFun R x : ℂ) * starRingEnd ℂ (schrodSchwartz ψ (τ - t) x) * F_src τ x) volume :=
    (hg_cd2.continuous.mul hF_c).integrable_of_hasCompactSupport hg_supp.mul_right
  have hint_sum : Integrable (fun x : R3 => ∑ j : Fin 3,
      (g x * deriv (fun a : ℝ => deriv (fun b : ℝ => u τ ((x + a • EuclideanSpace.single j (1 : ℝ)) +
        b • EuclideanSpace.single j (1 : ℝ))) 0) 0 -
      (cutoffFun R x : ℂ) * starRingEnd ℂ (schrodSchwartzD2 ψ j (τ - t) x) * u τ x)) volume :=
    integrable_finsetSum _ fun j _ => (hint_A j).sub (hint_B j)
  rw [integral_congr_ae (Eventually.of_forall hpt_rewrite),
    integral_sub (hint_sum.const_mul Complex.I) (hint_N.const_mul Complex.I),
    integral_const_mul, integral_const_mul]
  have hsum_int : ∫ x : R3, ∑ j : Fin 3,
        (g x * deriv (fun a : ℝ => deriv (fun b : ℝ => u τ ((x + a • EuclideanSpace.single j (1 : ℝ)) +
          b • EuclideanSpace.single j (1 : ℝ))) 0) 0 -
        (cutoffFun R x : ℂ) * starRingEnd ℂ (schrodSchwartzD2 ψ j (τ - t) x) * u τ x) =
      ∑ j : Fin 3, ∫ x : R3,
        (g x * deriv (fun a : ℝ => deriv (fun b : ℝ => u τ ((x + a • EuclideanSpace.single j (1 : ℝ)) +
          b • EuclideanSpace.single j (1 : ℝ))) 0) 0 -
        (cutoffFun R x : ℂ) * starRingEnd ℂ (schrodSchwartzD2 ψ j (τ - t) x) * u τ x) :=
    integral_finsetSum Finset.univ fun j _ => (hint_A j).sub (hint_B j)
  rw [hsum_int]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_sub (hint_A j) (hint_B j), ibp_coord_twice_3d hg_cd2 hg_supp hu_cd2 j]
  set v : R3 := EuclideanSpace.single j (1 : ℝ)
  have hχ_d1 : ∀ y : R3, HasDerivAt (fun b : ℝ => (cutoffFun R (y + b • v) : ℂ)) ((cutoffD1 R j y : ℝ) : ℂ) 0 := fun y => by
    have hline : HasDerivAt (fun b : ℝ => y + b • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add y
    have hfd : HasFDerivAt (cutoffFun R) (fderiv ℝ (cutoffFun R) y) (y + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]; exact ((contDiff_cutoffFun R).differentiable (by norm_num) y).hasFDerivAt
    have hreal := hfd.comp_hasDerivAt 0 hline
    have hd : fderiv ℝ (cutoffFun R) y v = cutoffD1 R j y := (cutoffD1_eq_fderiv R j y).symm
    rw [hd] at hreal
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hreal
  have hg_d1 : ∀ y : R3, deriv (fun b : ℝ => g (y + b • v)) 0 =
      (cutoffD1 R j y : ℂ) * starRingEnd ℂ (schrodSchwartz ψ (τ - t) y) +
      (cutoffFun R y : ℂ) * starRingEnd ℂ (schrodSchwartzD1 ψ j (τ - t) y) := fun y => by
    have hφ_d1 : HasDerivAt (fun b : ℝ => starRingEnd ℂ (schrodSchwartz ψ (τ - t) (y + b • v)))
        (starRingEnd ℂ (schrodSchwartzD1 ψ j (τ - t) y)) 0 :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_schrodSchwartz_coord ψ j (τ - t) y)
    have hd := ((hχ_d1 y).mul hφ_d1).deriv
    change deriv (fun b : ℝ => g (y + b • v)) 0 = _ at hd
    simpa only [zero_smul, add_zero] using hd
  have hg_d2 : ∀ x : R3,
      deriv (fun a : ℝ => deriv (fun b : ℝ => g ((x + a • v) + b • v)) 0) 0 =
      (cutoffD2 R j x : ℂ) * starRingEnd ℂ (schrodSchwartz ψ (τ - t) x) +
      2 * (cutoffD1 R j x : ℂ) * starRingEnd ℂ (schrodSchwartzD1 ψ j (τ - t) x) +
      (cutoffFun R x : ℂ) * starRingEnd ℂ (schrodSchwartzD2 ψ j (τ - t) x) := fun x => by
    simp_rw [hg_d1]
    have hχ_d2 : HasDerivAt (fun a : ℝ => (cutoffD1 R j (x + a • v) : ℂ)) (cutoffD2 R j x : ℂ) 0 := by
      have hline : HasDerivAt (fun a : ℝ => x + a • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add x
      have hfd : HasFDerivAt (cutoffD1 R j) (fderiv ℝ (cutoffD1 R j) x) (x + (0 : ℝ) • v) := by
        rw [zero_smul, add_zero]; exact ((contDiff_cutoffD1 R j).differentiable (by simp) x).hasFDerivAt
      have hreal := hfd.comp_hasDerivAt 0 hline
      have hd : fderiv ℝ (cutoffD1 R j) x v = cutoffD2 R j x := (cutoffD2_eq_fderiv R j x).symm
      rw [hd] at hreal
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hreal
    have hφ_d1 : HasDerivAt (fun a : ℝ => starRingEnd ℂ (schrodSchwartz ψ (τ - t) (x + a • v)))
        (starRingEnd ℂ (schrodSchwartzD1 ψ j (τ - t) x)) 0 :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_schrodSchwartz_coord ψ j (τ - t) x)
    have hφ_d2 : HasDerivAt (fun a : ℝ => starRingEnd ℂ (schrodSchwartzD1 ψ j (τ - t) (x + a • v)))
        (starRingEnd ℂ (schrodSchwartzD2 ψ j (τ - t) x)) 0 :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_schrodSchwartzD1_coord ψ j (τ - t) x)
    have hd := ((hχ_d2.mul hφ_d1).add ((hχ_d1 x).mul hφ_d2)).deriv
    change deriv (fun a : ℝ =>
      (cutoffD1 R j (x + a • v) : ℂ) * starRingEnd ℂ (schrodSchwartz ψ (τ - t) (x + a • v)) +
      (cutoffFun R (x + a • v) : ℂ) * starRingEnd ℂ (schrodSchwartzD1 ψ j (τ - t) (x + a • v))) 0 = _ at hd
    rw [hd]; simp only [zero_smul, add_zero]; ring
  have hint_g2u : Integrable (fun x : R3 =>
      deriv (fun a : ℝ => deriv (fun b : ℝ => g ((x + a • v) + b • v)) 0) 0 * u τ x) volume := by
    dsimp only [v]
    simp_rw [hd2_eq g hg_cd2 j]
    exact ((((contDiff_one_fderiv_apply hg_cd2 _).continuous_fderiv (by simp)).clm_apply continuous_const).mul
      hu_cont).integrable_of_hasCompactSupport
      ((hasCompactSupport_fderiv_apply (hasCompactSupport_fderiv_apply hg_supp _) _).mul_right)
  rw [← integral_sub hint_g2u (hint_B j)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only; rw [hg_d2 x]; ring

lemma duhamel_Err_pointwise_bound_g {a b : ℝ} {u : ℝ → R3 → ℂ} (hsch : ∀ τ ∈ Icc a b, ∃ f : SchwartzMap R3 ℂ, u τ = f)
    (ψ : SchwartzMap R3 ℂ) (t : ℝ) {M M6 : ℝ} (hM_pos : 0 < M) (hM6_nn : 0 ≤ M6)
    (hM6 : ∀ τ ∈ Icc a b, ∫ x : R3, ‖u τ x‖ ^ 6 ≤ M6)
    (hχ_bd : ∀ (R : ℝ), 0 < R → ∀ (j : Fin 3) (x : R3),
      (‖x‖ < R ∨ 2 * R < ‖x‖ → cutoffD1 R j x = 0 ∧ cutoffD2 R j x = 0) ∧
      |cutoffD1 R j x| ≤ M / R ∧ |cutoffD2 R j x| ≤ M / R ^ 2)
    (hD1_int : ∀ (j : Fin 3) (σ : ℝ), Integrable (fun x : R3 => ‖schrodSchwartzD1 ψ j σ x‖ ^ 2) volume)
    {R : ℝ} (hR : 0 < R) {τ : ℝ} (hτ : τ ∈ Icc a b) :
    ‖duhamelErr_g u ψ t R τ‖ ≤
      ∑ j : Fin 3, (2 * M / R * ‖ψ.toLp 2 volume‖ * M6 ^ (1 / 6 : ℝ) *
          ((volume (Metric.ball (0 : R3) 1)) ^ (1 / 3 : ℝ)).toReal +
        4 * M * (∫ x in {x : R3 | R ≤ ‖x‖}, ‖schrodSchwartzD1 ψ j (τ - t) x‖ ^ 2) ^ (1 / 2 : ℝ) *
          M6 ^ (1 / 6 : ℝ) * ((volume (Metric.ball (0 : R3) 1)) ^ (1 / 3 : ℝ)).toReal) := by
  set Cvol : ℝ := ((volume (Metric.ball (0 : R3) 1)) ^ (1 / 3 : ℝ)).toReal
  have hvol_ne_top : (volume (Metric.ball (0 : R3) 1)) ^ (1 / 3 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_ball_lt_top.ne
  have hCvol_nn : 0 ≤ Cvol := ENNReal.toReal_nonneg
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  obtain ⟨f, hf⟩ := hsch τ hτ
  have hu_m : AEStronglyMeasurable (u τ) volume := by rw [hf]; exact f.continuous.aestronglyMeasurable
  have hu6_int : Integrable (fun x : R3 => ‖u τ x‖ ^ 6) volume := by
    rw [hf]; exact (f.memLp 6 volume).integrable_norm_pow (by norm_num)
  have hφ_m : AEStronglyMeasurable (schrodSchwartz ψ (τ - t)) volume :=
    (continuous_schrodSchwartz_x ψ (τ - t)).aestronglyMeasurable
  have hD1_m : AEStronglyMeasurable (schrodSchwartzD1 ψ j (τ - t)) volume :=
    (continuous_schrodSchwartzD1_x ψ j (τ - t)).aestronglyMeasurable
  let A : Set R3 := {x : R3 | R ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * R}
  have hA_m : MeasurableSet A :=
    (measurableSet_le measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have h1 : ENNReal.ofReal ‖∫ x : R3, ((cutoffD2 R j x : ℂ) * starRingEnd ℂ (schrodSchwartz ψ (τ - t) x) +
        2 * (cutoffD1 R j x : ℂ) * starRingEnd ℂ (schrodSchwartzD1 ψ j (τ - t) x)) * u τ x‖ ≤
      ENNReal.ofReal (M / R ^ 2) * (∫⁻ x in A, ENNReal.ofReal (‖schrodSchwartz ψ (τ - t) x‖ * ‖u τ x‖)) +
      ENNReal.ofReal (2 * M / R) * (∫⁻ x in A, ENNReal.ofReal (‖schrodSchwartzD1 ψ j (τ - t) x‖ * ‖u τ x‖)) := by
    have hint_err : Integrable (fun x : R3 =>
        ((cutoffD2 R j x : ℂ) * starRingEnd ℂ (schrodSchwartz ψ (τ - t) x) +
          2 * (cutoffD1 R j x : ℂ) * starRingEnd ℂ (schrodSchwartzD1 ψ j (τ - t) x)) * u τ x) volume := by
      have hc : Continuous (fun x : R3 =>
          ((cutoffD2 R j x : ℂ) * starRingEnd ℂ (schrodSchwartz ψ (τ - t) x) +
            2 * (cutoffD1 R j x : ℂ) * starRingEnd ℂ (schrodSchwartzD1 ψ j (τ - t) x)) * u τ x) := by
        have hφ_c : Continuous (schrodSchwartz ψ (τ - t)) := continuous_schrodSchwartz_x ψ (τ - t)
        have hD1_c : Continuous (schrodSchwartzD1 ψ j (τ - t)) := continuous_schrodSchwartzD1_x ψ j (τ - t)
        have hu_c : Continuous (u τ) := by rw [hf]; exact f.continuous
        exact (((Complex.continuous_ofReal.comp (continuous_cutoffD2 R j)).mul (Complex.continuous_conj.comp hφ_c)).add
          ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_cutoffD1 R j))).mul
            (Complex.continuous_conj.comp hD1_c))).mul hu_c
      refine hc.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) (2 * R)) fun x hx => ?_)
      by_contra hnot
      have hgt : 2 * R < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hnot
      have h0 := (hχ_bd R hR j x).1 (Or.inr hgt)
      exact hx (by dsimp only; rw [h0.1, h0.2]; simp)
    refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans ?_
    have hm1 : AEMeasurable (fun a : R3 => ENNReal.ofReal (M / R ^ 2) *
        ENNReal.ofReal (‖schrodSchwartz ψ (τ - t) a‖ * ‖u τ a‖)) (volume.restrict A) :=
      aemeasurable_const.mul ((hφ_m.norm.mul hu_m.norm).aemeasurable.ennreal_ofReal.mono_measure Measure.restrict_le_self)
    rw [ofReal_integral_eq_lintegral_ofReal hint_err.norm (Eventually.of_forall fun _ => norm_nonneg _),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left' hm1, ← lintegral_indicator hA_m]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      have hbd := hχ_bd R hR j x
      have hpt : ‖((cutoffD2 R j x : ℂ) * starRingEnd ℂ (schrodSchwartz ψ (τ - t) x) +
            2 * (cutoffD1 R j x : ℂ) * starRingEnd ℂ (schrodSchwartzD1 ψ j (τ - t) x)) * u τ x‖ ≤
          (M / R ^ 2) * (‖schrodSchwartz ψ (τ - t) x‖ * ‖u τ x‖) +
          (2 * M / R) * (‖schrodSchwartzD1 ψ j (τ - t) x‖ * ‖u τ x‖) := by
        rw [norm_mul]
        refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)).trans ?_
        rw [add_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Complex.norm_conj, Complex.norm_conj, Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_ofNat]
        refine add_le_add ?_ ?_
        · rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hbd.2.2 (by positivity)
        · have h2 : 2 * |cutoffD1 R j x| ≤ 2 * M / R := by
            have := mul_le_mul_of_nonneg_left hbd.2.1 (by norm_num : (0 : ℝ) ≤ 2)
            linarith [show 2 * (M / R) = 2 * M / R by ring]
          rw [mul_assoc (2 * |cutoffD1 R j x|)]
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
      refine (ENNReal.ofReal_le_ofReal hpt).trans_eq ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (p := M / R ^ 2) (by positivity),
        ENNReal.ofReal_mul (p := 2 * M / R) (by positivity)]
    · rw [Set.indicator_of_notMem hx]
      have hor : ‖x‖ < R ∨ 2 * R < ‖x‖ := by
        simp only [A, Set.mem_ofPred_eq, not_and_or, not_le] at hx; exact hx
      have h0 := (hχ_bd R hR j x).1 hor
      rw [h0.1, h0.2]; simp
  have hA_φ := annulus_holder_bound hR hφ_m hu_m hu6_int
  have hA_D1 := annulus_holder_bound hR hD1_m hu_m hu6_int
  have hu6_le : ENNReal.ofReal ((∫ x : R3, ‖u τ x‖ ^ 6) ^ (1 / 6 : ℝ)) ≤ ENNReal.ofReal (M6 ^ (1 / 6 : ℝ)) :=
    ENNReal.ofReal_le_ofReal (rpow_le_rpow (integral_nonneg fun _ => by positivity) (hM6 τ hτ) (by norm_num))
  have hφ_le : (∫⁻ x in {x : R3 | R ≤ ‖x‖}, ENNReal.ofReal (‖schrodSchwartz ψ (τ - t) x‖ ^ 2)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal ‖ψ.toLp 2 volume‖ := by
    have h2 : ∫⁻ x in {x : R3 | R ≤ ‖x‖}, ENNReal.ofReal (‖schrodSchwartz ψ (τ - t) x‖ ^ 2) ≤
        ENNReal.ofReal (‖ψ.toLp 2 volume‖ ^ 2) := by
      rw [← (schrodSchwartz_L2_const ψ (τ - t)).2,
        ofReal_integral_eq_lintegral_ofReal (schrodSchwartz_L2_const ψ (τ - t)).1
          (Eventually.of_forall fun _ => sq_nonneg _)]
      exact setLIntegral_le_lintegral _ _
    refine (ENNReal.rpow_le_rpow h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
      ← rpow_natCast ‖ψ.toLp 2 volume‖ 2, ← rpow_mul (norm_nonneg _)]
    norm_num
  have hD1_eq : (∫⁻ x in {x : R3 | R ≤ ‖x‖}, ENNReal.ofReal (‖schrodSchwartzD1 ψ j (τ - t) x‖ ^ 2)) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal ((∫ x in {x : R3 | R ≤ ‖x‖}, ‖schrodSchwartzD1 ψ j (τ - t) x‖ ^ 2) ^ (1 / 2 : ℝ)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hD1_int j (τ - t)).integrableOn
      (Eventually.of_forall fun _ => sq_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num)]
  have hvol_eq : (volume (Metric.ball (0 : R3) 1)) ^ (1 / 3 : ℝ) = ENNReal.ofReal Cvol :=
    (ENNReal.ofReal_toReal hvol_ne_top).symm
  have hterm1 : ENNReal.ofReal (M / R ^ 2) * (∫⁻ x in A, ENNReal.ofReal (‖schrodSchwartz ψ (τ - t) x‖ * ‖u τ x‖)) ≤
      ENNReal.ofReal (2 * M / R * ‖ψ.toLp 2 volume‖ * M6 ^ (1 / 6 : ℝ) * Cvol) := by
    refine (mul_le_mul' le_rfl hA_φ).trans ?_
    rw [hvol_eq]
    refine (mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' (mul_le_mul' hφ_le hu6_le) le_rfl) le_rfl)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp [hR.ne']
  have hterm2 : ENNReal.ofReal (2 * M / R) * (∫⁻ x in A, ENNReal.ofReal (‖schrodSchwartzD1 ψ j (τ - t) x‖ * ‖u τ x‖)) ≤
      ENNReal.ofReal (4 * M * (∫ x in {x : R3 | R ≤ ‖x‖}, ‖schrodSchwartzD1 ψ j (τ - t) x‖ ^ 2) ^ (1 / 2 : ℝ) *
        M6 ^ (1 / 6 : ℝ) * Cvol) := by
    refine (mul_le_mul' le_rfl hA_D1).trans ?_
    rw [hvol_eq, hD1_eq]
    refine (mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hu6_le) le_rfl) le_rfl)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp [hR.ne']; ring
  have htot := h1.trans (add_le_add hterm1 hterm2)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at htot
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htot

lemma duhamel_cutoff_eq_g {a b : ℝ} {u F_src : ℝ → R3 → ℂ}
    (hsmooth : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc a b ×ˢ univ))
    (hsch : ∀ τ ∈ Icc a b, ∃ f : SchwartzMap R3 ℂ, u τ = f)
    (hF_cont : ContinuousOn (Function.uncurry F_src) (Icc a b ×ˢ univ))
    (hF_eq : ∀ τ ∈ Ioo a b, ∀ x : R3, Complex.I * deriv (u · x) τ + Δ (u τ) x = F_src τ x)
    (ψ : SchwartzMap R3 ℂ) {t₁ t₀ : ℝ} (t : ℝ) (ht₁ : t₁ ∈ Icc a b) (ht₀ : t₀ ∈ Icc a b) {R : ℝ} (hR : 0 < R) :
    duhamelF_g u ψ t R t₀ - duhamelF_g u ψ t R t₁ =
      Complex.I * (∫ τ in t₁..t₀, duhamelErr_g u ψ t R τ) -
      Complex.I * (∫ τ in t₁..t₀, duhamelSrc_g F_src ψ t R τ) := by
  have hF_c := continuousOn_duhamelF_g hsmooth.continuousOn ψ t hR
  have hErr_int : IntervalIntegrable (duhamelErr_g u ψ t R) volume t₁ t₀ :=
    ((continuousOn_duhamelErr_g hsmooth.continuousOn ψ t hR).mono (Set.uIcc_subset_Icc ht₁ ht₀)).intervalIntegrable
  have hS_int : IntervalIntegrable (duhamelSrc_g F_src ψ t R) volume t₁ t₀ :=
    ((continuousOn_duhamelSrc_g hF_cont ψ t hR).mono (Set.uIcc_subset_Icc ht₁ ht₀)).intervalIntegrable
  have hder : ∀ τ ∈ Ioo a b, HasDerivAt (duhamelF_g u ψ t R)
      (Complex.I * duhamelErr_g u ψ t R τ - Complex.I * duhamelSrc_g F_src ψ t R τ) τ := fun τ hτ => by
    rw [← duhamel_cutoff_ibp_g hsmooth hsch ψ t hR (Ioo_subset_Icc_self hτ) hF_cont (hF_eq τ hτ)]
    exact duhamel_cutoff_deriv_step1_g hsmooth hsch ψ t hR hτ
  have hftc : ∫ τ in t₁..t₀, (Complex.I * duhamelErr_g u ψ t R τ - Complex.I * duhamelSrc_g F_src ψ t R τ) =
      duhamelF_g u ψ t R t₀ - duhamelF_g u ψ t R t₁ := by
    rcases le_total t₁ t₀ with hle | hle
    · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
        (hF_c.mono (Icc_subset_Icc ht₁.1 ht₀.2))
        (fun τ hτ => hder τ ⟨lt_of_le_of_lt ht₁.1 hτ.1, lt_of_lt_of_le hτ.2 ht₀.2⟩)
        ((hErr_int.const_mul Complex.I).sub (hS_int.const_mul Complex.I))
    · rw [intervalIntegral.integral_symm]
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
        (hF_c.mono (Icc_subset_Icc ht₀.1 ht₁.2))
        (fun τ hτ => hder τ ⟨lt_of_le_of_lt ht₀.1 hτ.1, lt_of_lt_of_le hτ.2 ht₁.2⟩)
        (((hErr_int.const_mul Complex.I).sub (hS_int.const_mul Complex.I)).symm)
      rw [h1]; ring
  rw [← hftc, intervalIntegral.integral_sub (hErr_int.const_mul Complex.I) (hS_int.const_mul Complex.I),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

lemma duhamel_F_tendsto_g {a b : ℝ} {u : ℝ → R3 → ℂ}
    (hsch : ∀ τ ∈ Icc a b, ∃ f : SchwartzMap R3 ℂ, u τ = f)
    (ψ : SchwartzMap R3 ℂ) (t : ℝ) {σ : ℝ} (hσ : σ ∈ Icc a b) :
    Tendsto (fun n : ℕ => duhamelF_g u ψ t ((n : ℝ) + 1) σ)
      atTop (𝓝 (inner ℂ (schrodL2 (σ - t) (ψ.toLp 2 volume)) (toL2 (u σ)))) := by
  unfold duhamelF_g
  obtain ⟨f, hf⟩ := hsch σ hσ
  have hmem : MemLp (u σ) 2 volume := by rw [hf]; exact f.memLp 2 volume
  have hinner : inner ℂ (schrodL2 (σ - t) (ψ.toLp 2 volume)) (toL2 (u σ)) =
      ∫ x : R3, starRingEnd ℂ (schrodSchwartz ψ (σ - t) x) * u σ x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [schrodSchwartz_ae_eq ψ (σ - t), toL2_coeFn hmem] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, mul_comm]
  rw [hinner]
  have hdom : Integrable (fun x : R3 => ‖schrodSchwartz ψ (σ - t) x‖ * ‖u σ x‖) volume :=
    ((Lp.memLp (schrodL2 (σ - t) (ψ.toLp 2 volume))).ae_eq (schrodSchwartz_ae_eq ψ (σ - t))).norm.integrable_mul
      hmem.norm
  refine tendsto_integral_of_dominated_convergence (fun x => ‖schrodSchwartz ψ (σ - t) x‖ * ‖u σ x‖)
    (fun n => by
      rw [hf]
      have h1 : Continuous (schrodSchwartz ψ (σ - t)) := continuous_schrodSchwartz_x ψ (σ - t)
      exact (((Complex.continuous_ofReal.comp (contDiff_cutoffFun ((n : ℝ) + 1)).continuous).mul
        (Complex.continuous_conj.comp h1)).mul f.continuous).aestronglyMeasurable)
    hdom
    (fun n => Eventually.of_forall fun x => by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (cutoffFun_nonneg _ _), Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (cutoffFun_le_one _ _)) (norm_nonneg _))
    (Eventually.of_forall fun x => by
      obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
      have hle : ‖x‖ ≤ (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      dsimp only
      rw [cutoffFun_eq_one_of_norm_le (by positivity) hle, Complex.ofReal_one, one_mul])

lemma duhamel_Err_tendsto_g {a b : ℝ} {u : ℝ → R3 → ℂ}
    (hcont : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ univ))
    (hsch : ∀ τ ∈ Icc a b, ∃ f : SchwartzMap R3 ℂ, u τ = f)
    {M6 : ℝ} (hM6_nn : 0 ≤ M6) (hM6 : ∀ τ ∈ Icc a b, ∫ x : R3, ‖u τ x‖ ^ 6 ≤ M6)
    (ψ : SchwartzMap R3 ℂ) {t₁ t₀ : ℝ} (t : ℝ) (ht₁ : t₁ ∈ Icc a b) (ht₀ : t₀ ∈ Icc a b) :
    Tendsto (fun n : ℕ => ∫ τ in t₁..t₀, duhamelErr_g u ψ t ((n : ℝ) + 1) τ) atTop (𝓝 0) := by
  obtain ⟨M, hM_pos, hχ_bd⟩ := cutoffFun_deriv_bounds
  choose MD1 hMD1_nn hMD1 using fun j : Fin 3 => schrodSchwartzD1_L2_const ψ j
  set Cvol : ℝ := ((volume (Metric.ball (0 : R3) 1)) ^ (1 / 3 : ℝ)).toReal
  have hCvol_nn : 0 ≤ Cvol := ENNReal.toReal_nonneg
  set M_D1_max : ℝ := Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ fun j : Fin 3 => Real.sqrt (MD1 j)
  set C_dom : ℝ := 3 * (2 * M * ‖ψ.toLp 2 volume‖ + 4 * M * M_D1_max) * M6 ^ (1 / 6 : ℝ) * Cvol
  have hpt : ∀ (n : ℕ) (τ : ℝ), τ ∈ Icc a b →
      ‖duhamelErr_g u ψ t ((n : ℝ) + 1) τ‖ ≤
        ∑ j : Fin 3, (2 * M / ((n : ℝ) + 1) * ‖ψ.toLp 2 volume‖ * M6 ^ (1 / 6 : ℝ) * Cvol +
          4 * M * (∫ x in {x : R3 | (n : ℝ) + 1 ≤ ‖x‖}, ‖schrodSchwartzD1 ψ j (τ - t) x‖ ^ 2) ^ (1 / 2 : ℝ) *
            M6 ^ (1 / 6 : ℝ) * Cvol) := fun n τ hτ =>
    duhamel_Err_pointwise_bound_g hsch ψ t hM_pos hM6_nn hM6 hχ_bd (fun j σ => (hMD1 j σ).1) (by positivity) hτ
  have h0 : (0 : ℂ) = ∫ _τ in t₁..t₀, (0 : ℂ) := by simp
  rw [h0]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C_dom)
    (Eventually.of_forall fun n =>
      ((continuousOn_duhamelErr_g hcont ψ t (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mono
        (Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ht₁ ht₀))).aestronglyMeasurable measurableSet_uIoc)
    (Eventually.of_forall fun n => Eventually.of_forall fun τ hτ => by
      have hτ_icc : τ ∈ Icc a b := Set.uIcc_subset_Icc ht₁ ht₀ (Set.uIoc_subset_uIcc hτ)
      refine (hpt n τ hτ_icc).trans ?_
      have hR_ge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hsum_le : ∑ j : Fin 3, (2 * M / ((n : ℝ) + 1) * ‖ψ.toLp 2 volume‖ * M6 ^ (1 / 6 : ℝ) * Cvol +
            4 * M * (∫ x in {x : R3 | (n : ℝ) + 1 ≤ ‖x‖}, ‖schrodSchwartzD1 ψ j (τ - t) x‖ ^ 2) ^ (1 / 2 : ℝ) *
              M6 ^ (1 / 6 : ℝ) * Cvol) ≤
          ∑ _j : Fin 3, ((2 * M * ‖ψ.toLp 2 volume‖ + 4 * M * M_D1_max) * M6 ^ (1 / 6 : ℝ) * Cvol) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 : 2 * M / ((n : ℝ) + 1) ≤ 2 * M := div_le_self (by positivity) hR_ge1
        have h2 : (∫ x in {x : R3 | (n : ℝ) + 1 ≤ ‖x‖}, ‖schrodSchwartzD1 ψ j (τ - t) x‖ ^ 2) ^ (1 / 2 : ℝ) ≤ M_D1_max := by
          have hle : ∫ x in {x : R3 | (n : ℝ) + 1 ≤ ‖x‖}, ‖schrodSchwartzD1 ψ j (τ - t) x‖ ^ 2 ≤ MD1 j := by
            rw [← (hMD1 j (τ - t)).2]
            exact setIntegral_le_integral (hMD1 j (τ - t)).1 (Eventually.of_forall fun _ => sq_nonneg _)
          have hr := rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _) hle (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rw [← Real.sqrt_eq_rpow (MD1 j)] at hr
          exact hr.trans (Finset.le_sup' (fun k : Fin 3 => Real.sqrt (MD1 k)) (Finset.mem_univ j))
        have hA : 2 * M / ((n : ℝ) + 1) * ‖ψ.toLp 2 volume‖ ≤ 2 * M * ‖ψ.toLp 2 volume‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        have hB : 4 * M * (∫ x in {x : R3 | (n : ℝ) + 1 ≤ ‖x‖}, ‖schrodSchwartzD1 ψ j (τ - t) x‖ ^ 2) ^ (1 / 2 : ℝ) ≤
            4 * M * M_D1_max := mul_le_mul_of_nonneg_left h2 (by positivity)
        have hC : 0 ≤ M6 ^ (1 / 6 : ℝ) * Cvol := by positivity
        nlinarith
      exact hsum_le.trans_eq (by simp [C_dom]; ring))
    intervalIntegrable_const
    (Eventually.of_forall fun τ hτ => by
      have hτ_icc : τ ∈ Icc a b := Set.uIcc_subset_Icc ht₁ ht₀ (Set.uIoc_subset_uIcc hτ)
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => hpt n τ hτ_icc) ?_
      have hzero : (0 : ℝ) = ∑ _j : Fin 3, (0 : ℝ) := by simp
      rw [hzero]
      refine tendsto_finsetSum _ fun j _ => ?_
      have h1 : Tendsto (fun n : ℕ => 2 * M / ((n : ℝ) + 1) * ‖ψ.toLp 2 volume‖ * M6 ^ (1 / 6 : ℝ) * Cvol) atTop (𝓝 0) := by
        have hmul := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul
          (2 * M * ‖ψ.toLp 2 volume‖ * M6 ^ (1 / 6 : ℝ) * Cvol)
        rw [mul_zero] at hmul
        exact hmul.congr fun n => by ring
      have htail : Tendsto (fun n : ℕ => ∫ x in {x : R3 | (n : ℝ) + 1 ≤ ‖x‖}, ‖schrodSchwartzD1 ψ j (τ - t) x‖ ^ 2)
          atTop (𝓝 0) := by
        have h0' : (0 : ℝ) = ∫ _x : R3, (0 : ℝ) := by simp
        rw [h0']
        have hrewrite : (fun n : ℕ => ∫ x in {x : R3 | (n : ℝ) + 1 ≤ ‖x‖}, ‖schrodSchwartzD1 ψ j (τ - t) x‖ ^ 2) =
            fun n : ℕ => ∫ x : R3, ({x : R3 | (n : ℝ) + 1 ≤ ‖x‖}).indicator (fun x => ‖schrodSchwartzD1 ψ j (τ - t) x‖ ^ 2) x := by
          ext n; rw [integral_indicator (measurableSet_le measurable_const continuous_norm.measurable)]
        rw [hrewrite]
        refine tendsto_integral_of_dominated_convergence (fun x => ‖schrodSchwartzD1 ψ j (τ - t) x‖ ^ 2)
          (fun n => (hMD1 j (τ - t)).1.aestronglyMeasurable.indicator
            (measurableSet_le measurable_const continuous_norm.measurable))
          (hMD1 j (τ - t)).1
          (fun n => Eventually.of_forall fun x => by
            rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)]
            exact Set.indicator_le_self' (fun _ _ => sq_nonneg _) x)
          (Eventually.of_forall fun x => by
            obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
            refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
            have hlt : ‖x‖ < (n : ℝ) + 1 := by
              have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              linarith
            dsimp only
            exact (Set.indicator_of_notMem (by simp [not_le.mpr hlt]) _).symm)
      have h2 : Tendsto (fun n : ℕ => 4 * M *
          (∫ x in {x : R3 | (n : ℝ) + 1 ≤ ‖x‖}, ‖schrodSchwartzD1 ψ j (τ - t) x‖ ^ 2) ^ (1 / 2 : ℝ) *
          M6 ^ (1 / 6 : ℝ) * Cvol) atTop (𝓝 0) := by
        have hr : Tendsto (fun n : ℕ =>
            (∫ x in {x : R3 | (n : ℝ) + 1 ≤ ‖x‖}, ‖schrodSchwartzD1 ψ j (τ - t) x‖ ^ 2) ^ (1 / 2 : ℝ))
            atTop (𝓝 0) := by
          have := (Real.continuous_sqrt.tendsto 0).comp htail
          rw [Real.sqrt_zero] at this
          exact this.congr fun n => by dsimp only [Function.comp_apply]; rw [Real.sqrt_eq_rpow]
        have hmul := hr.const_mul (4 * M * M6 ^ (1 / 6 : ℝ) * Cvol)
        rw [mul_zero] at hmul
        exact hmul.congr fun n => by ring
      simpa using h1.add h2)

end GeneralizedDuhamel


/- ### Short-Time Part 1: Generalized `integrableOn_NL_L2_gen`, `duhamel_L2_tendsto_g`, and `B8_s_finite` -/

section ShortTimePart1

open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace NLSCritical
open scoped ENNReal InnerProductSpace Laplacian ContDiff Topology

lemma memLp_schwartz_NL (f : SchwartzMap R3 ℂ) :
    MemLp (fun x : R3 => ((‖f x‖ ^ 4 : ℝ) : ℂ) * f x) 2 volume := by
  obtain ⟨C, hC⟩ := f.decay' 0 0
  set M := max C 0
  have hM : ∀ x, ‖(f : R3 → ℂ) x‖ ≤ M := fun x => by
    have hx := hC x; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hx
    exact hx.trans (le_max_left _ _)
  have hmem : MemLp (fun x : R3 => (M ^ 4 : ℝ) • (f : R3 → ℂ) x) 2 volume :=
    (f.memLp 2 volume).const_smul (M ^ 4)
  refine hmem.mono ?_ (Eventually.of_forall fun x => ?_)
  · exact ((Complex.continuous_ofReal.comp (f.continuous.norm.pow 4)).mul f.continuous).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hM x) 4) (norm_nonneg _)

lemma norm_toL2_NL_sq {f : SchwartzMap R3 ℂ} :
    ‖toL2 (fun x : R3 => ((‖f x‖ ^ 4 : ℝ) : ℂ) * f x)‖ ^ 2 = ∫ x : R3, ‖f x‖ ^ 10 := by
  have h := memLp_schwartz_NL f
  have hae := toL2_coeFn h
  have hsq_eq : ∀ x : R3, ‖((‖f x‖ ^ 4 : ℝ) : ℂ) * f x‖ ^ 2 = ‖f x‖ ^ 10 := fun x => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; ring
  have hint : Integrable (fun x : R3 => ‖f x‖ ^ 10) volume :=
    h.norm.integrable_sq.congr (Eventually.of_forall fun x => by dsimp only; exact hsq_eq x)
  have h2 : eLpNorm (toL2 (fun x : R3 => ((‖f x‖ ^ 4 : ℝ) : ℂ) * f x) : R3 → ℂ) 2 volume =
      (∫⁻ x : R3, ENNReal.ofReal (‖f x‖ ^ 10)) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_congr_ae hae, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    congr 1; refine lintegral_congr fun x => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), rpow_two, hsq_eq]
  rw [Lp.norm_def, ← ENNReal.toReal_pow, h2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one,
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => by positivity),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => by positivity)]

/-- Strong measurability in `L2R3` on `[a, b]` of any `ContinuousOn` family `F` with `F τ ∈ L^2`. -/
lemma aestronglyMeasurable_toL2_of_continuousOn {a b : ℝ} {F : ℝ → R3 → ℂ}
    (hcont : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ))
    (hmem : ∀ τ ∈ Icc a b, MemLp (F τ) 2 volume) :
    AEStronglyMeasurable (fun τ => toL2 (F τ)) (volume.restrict (Icc a b)) := by
  let fn : ℕ → ℝ → R3 → ℂ := fun n τ x => ((cutoffFun ((n : ℝ) + 1) x : ℝ) : ℂ) * F τ x
  have hfn_L2 : ∀ n : ℕ, ∀ τ ∈ Icc a b, MemLp (fn n τ) 2 volume := fun n τ hτ => by
    refine (hmem τ hτ).mono ?_ (Eventually.of_forall fun x => ?_)
    · exact (Complex.continuous_ofReal.comp (contDiff_cutoffFun ((n : ℝ) + 1)).continuous).aestronglyMeasurable.mul
        (hmem τ hτ).aestronglyMeasurable
    · dsimp only [fn]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cutoffFun_nonneg _ _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (cutoffFun_le_one _ _)
  let Fn : ℕ → ℝ → L2R3 := fun n τ => toL2 (fn n τ)
  have hFn_cont : ∀ n : ℕ, ContinuousOn (Fn n) (Icc a b) := by
    intro n
    set R : ℝ := (n : ℝ) + 1
    have hR : 0 < R := by positivity
    have hcomp : IsCompact (Icc a b ×ˢ Metric.closedBall (0 : R3) (2 * R)) :=
      isCompact_Icc.prod (isCompact_closedBall _ _)
    obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn (hcont.mono (Set.prod_mono_right (Set.subset_univ _)))
    set B0 := max B 0
    have hB0 : ∀ τ ∈ Icc a b, ∀ x ∈ Metric.closedBall (0 : R3) (2 * R), ‖F τ x‖ ≤ B0 := fun τ hτ x hx =>
      (hB (τ, x) ⟨hτ, hx⟩).trans (le_max_left _ _)
    have hball_int : Integrable (fun x : R3 => if ‖x‖ ≤ 2 * R then (1 : ℝ) else 0) volume := by
      have hind : (fun x : R3 => if ‖x‖ ≤ 2 * R then (1 : ℝ) else 0) =
          (Metric.closedBall (0 : R3) (2 * R)).indicator (fun _ => (1 : ℝ)) := by
        ext x; simp [Set.indicator, Metric.mem_closedBall, dist_zero_right]
      rw [hind]
      exact (integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const (hs := measure_closedBall_lt_top.ne))
    intro τ₀ hτ₀
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    have hsq : ∀ τ ∈ Icc a b, ‖Fn n τ - Fn n τ₀‖ ^ 2 = ∫ x : R3, ‖fn n τ x - fn n τ₀ x‖ ^ 2 := fun τ hτ => by
      have h1 := hfn_L2 n τ hτ
      have h0 := hfn_L2 n τ₀ hτ₀
      have hae : ((Fn n τ - Fn n τ₀ : L2R3) : R3 → ℂ) =ᵐ[volume] fun x => fn n τ x - fn n τ₀ x := by
        filter_upwards [Lp.coeFn_sub (Fn n τ) (Fn n τ₀), toL2_coeFn h1, toL2_coeFn h0] with x ha hb hc
        rw [ha, Pi.sub_apply, hb, hc]
      have hmem_s := (Lp.memLp (Fn n τ - Fn n τ₀)).ae_eq hae
      have h2 : eLpNorm ((Fn n τ - Fn n τ₀ : L2R3) : R3 → ℂ) 2 volume =
          (∫⁻ x : R3, ENNReal.ofReal (‖fn n τ x - fn n τ₀ x‖ ^ 2)) ^ (1 / 2 : ℝ) := by
        rw [eLpNorm_congr_ae hae, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
        simp only [ENNReal.toReal_ofNat]
        congr 1; refine lintegral_congr fun x => ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), rpow_two]
      rw [Lp.norm_def, ← ENNReal.toReal_pow, h2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one,
        ← ofReal_integral_eq_lintegral_ofReal hmem_s.norm.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _),
        ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
    have hsq_lim : Tendsto (fun τ => ∫ x : R3, ‖fn n τ x - fn n τ₀ x‖ ^ 2) (𝓝[Icc a b] τ₀) (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _x : R3, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun x => (2 * B0) ^ 2 * if ‖x‖ ≤ 2 * R then (1 : ℝ) else 0)
        (eventually_nhdsWithin_of_forall fun τ hτ =>
          (((hfn_L2 n τ hτ).aestronglyMeasurable.sub (hfn_L2 n τ₀ hτ₀).aestronglyMeasurable).norm.pow 2))
        (eventually_nhdsWithin_of_forall fun τ hτ => Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          by_cases hx : ‖x‖ ≤ 2 * R
          · rw [if_pos hx, mul_one]
            have hx_b : x ∈ Metric.closedBall (0 : R3) (2 * R) := by rwa [Metric.mem_closedBall, dist_zero_right]
            have hle1 : ‖fn n τ x‖ ≤ B0 := by
              dsimp only [fn]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cutoffFun_nonneg _ _)]
              exact (mul_le_of_le_one_left (norm_nonneg _) (cutoffFun_le_one _ _)).trans (hB0 τ hτ x hx_b)
            have hle2 : ‖fn n τ₀ x‖ ≤ B0 := by
              dsimp only [fn]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cutoffFun_nonneg _ _)]
              exact (mul_le_of_le_one_left (norm_nonneg _) (cutoffFun_le_one _ _)).trans (hB0 τ₀ hτ₀ x hx_b)
            have hsub : ‖fn n τ x - fn n τ₀ x‖ ≤ 2 * B0 := (norm_sub_le _ _).trans (by linarith)
            exact pow_le_pow_left₀ (norm_nonneg _) hsub 2
          · rw [if_neg hx, mul_zero]
            have h0c : cutoffFun ((n : ℝ) + 1) x = 0 := cutoffFun_eq_zero_of_le_norm hR (le_of_not_ge hx)
            simp [fn, h0c])
        (hball_int.const_mul ((2 * B0) ^ 2))
        (Eventually.of_forall fun x => by
          have hc_t : ContinuousWithinAt (fun τ => F τ x) (Icc a b) τ₀ :=
            (hcont.comp (continuous_id.prodMk continuous_const).continuousOn (fun τ hτ => ⟨hτ, Set.mem_univ x⟩)) τ₀ hτ₀
          have hfn_t : Tendsto (fun τ => fn n τ x - fn n τ₀ x) (𝓝[Icc a b] τ₀) (𝓝 0) := by
            have := ((hc_t.const_mul ((cutoffFun ((n : ℝ) + 1) x : ℝ) : ℂ)).sub_const (fn n τ₀ x))
            simpa [fn] using this
          simpa using (hfn_t.norm).pow 2)
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr' (eventually_nhdsWithin_of_forall fun τ hτ => ?_)
    dsimp only [Function.comp_apply]
    rw [← hsq τ hτ, Real.sqrt_sq (norm_nonneg _)]
  have hFn_tendsto : ∀ τ ∈ Icc a b, Tendsto (fun n => Fn n τ) atTop (𝓝 (toL2 (F τ))) := by
    intro τ hτ
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : ∀ n : ℕ, ‖Fn n τ - toL2 (F τ)‖ ^ 2 = ∫ x : R3, (1 - cutoffFun ((n : ℝ) + 1) x) ^ 2 * ‖F τ x‖ ^ 2 := fun n => by
      have h1 := hfn_L2 n τ hτ
      have h2 := hmem τ hτ
      have hae : ((Fn n τ - toL2 (F τ) : L2R3) : R3 → ℂ) =ᵐ[volume]
          fun x => ((cutoffFun ((n : ℝ) + 1) x - 1 : ℝ) : ℂ) * F τ x := by
        filter_upwards [Lp.coeFn_sub (Fn n τ) (toL2 (F τ)), toL2_coeFn h1, toL2_coeFn h2] with x ha hb hc
        rw [ha, Pi.sub_apply, hb, hc]; dsimp only [fn]; push_cast; ring
      have hmem_s := (Lp.memLp (Fn n τ - toL2 (F τ))).ae_eq hae
      have hpt : ∀ x : R3, ‖((cutoffFun ((n : ℝ) + 1) x - 1 : ℝ) : ℂ) * F τ x‖ ^ 2 =
          (1 - cutoffFun ((n : ℝ) + 1) x) ^ 2 * ‖F τ x‖ ^ 2 := fun x => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
      have hint : Integrable (fun x : R3 => (1 - cutoffFun ((n : ℝ) + 1) x) ^ 2 * ‖F τ x‖ ^ 2) volume :=
        hmem_s.norm.integrable_sq.congr (Eventually.of_forall fun x => by dsimp only; exact hpt x)
      have he : eLpNorm ((Fn n τ - toL2 (F τ) : L2R3) : R3 → ℂ) 2 volume =
          (∫⁻ x : R3, ENNReal.ofReal ((1 - cutoffFun ((n : ℝ) + 1) x) ^ 2 * ‖F τ x‖ ^ 2)) ^ (1 / 2 : ℝ) := by
        rw [eLpNorm_congr_ae hae, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
        simp only [ENNReal.toReal_ofNat]
        congr 1; refine lintegral_congr fun x => ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), rpow_two, hpt]
      rw [Lp.norm_def, ← ENNReal.toReal_pow, he, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one,
        ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => by positivity),
        ENNReal.toReal_ofReal (integral_nonneg fun _ => by positivity)]
    have hsq_lim : Tendsto (fun n : ℕ => ∫ x : R3, (1 - cutoffFun ((n : ℝ) + 1) x) ^ 2 * ‖F τ x‖ ^ 2) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _x : R3, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun x => ‖F τ x‖ ^ 2)
        (fun n => (((continuous_const.sub (contDiff_cutoffFun _).continuous).pow 2).aestronglyMeasurable.mul
          ((hmem τ hτ).aestronglyMeasurable.norm.pow 2)))
        (hmem τ hτ).norm.integrable_sq
        (fun n => Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (by positivity)]
          have hle1 : (1 - cutoffFun ((n : ℝ) + 1) x) ^ 2 ≤ 1 := by
            have h0 := cutoffFun_nonneg ((n : ℝ) + 1) x
            have h1 := cutoffFun_le_one ((n : ℝ) + 1) x
            nlinarith
          exact mul_le_of_le_one_left (by positivity) hle1)
        (Eventually.of_forall fun x => by
          obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
          have hle : ‖x‖ ≤ (n : ℝ) + 1 := by
            have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
          dsimp only
          rw [cutoffFun_eq_one_of_norm_le (by positivity) hle]; ring)
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun n => ?_
    dsimp only [Function.comp_apply]
    rw [← hsq n, Real.sqrt_sq (norm_nonneg _)]
  exact aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (hFn_cont n).aestronglyMeasurable measurableSet_Icc)
    (ae_restrict_of_forall_mem measurableSet_Icc hFn_tendsto)

lemma integrableOn_NL_L2_gen {a b : ℝ} {u : ℝ → R3 → ℂ}
    (hcont : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ univ))
    (hsch : ∀ τ ∈ Icc a b, ∃ f : SchwartzMap R3 ℂ, u τ = f)
    (hL10 : ∫⁻ τ in Icc a b, ∫⁻ x : R3, ENNReal.ofReal (‖u τ x‖ ^ 10) ≠ ⊤) :
    IntegrableOn (fun τ => toL2 (fun x => ((‖u τ x‖ ^ 4 : ℝ) : ℂ) * u τ x)) (Icc a b) volume := by
  have hcont_NL : ContinuousOn (Function.uncurry fun τ x => ((‖u τ x‖ ^ 4 : ℝ) : ℂ) * u τ x) (Icc a b ×ˢ univ) :=
    (Complex.continuous_ofReal.comp_continuousOn (hcont.norm.pow 4)).mul hcont
  have hmem : ∀ τ ∈ Icc a b, MemLp (fun x => ((‖u τ x‖ ^ 4 : ℝ) : ℂ) * u τ x) 2 volume := fun τ hτ => by
    obtain ⟨f, hf⟩ := hsch τ hτ; rw [hf]; exact memLp_schwartz_NL f
  have hm := aestronglyMeasurable_toL2_of_continuousOn hcont_NL hmem
  refine ⟨hm, ?_⟩
  rw [← hasFiniteIntegral_norm_iff, hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => norm_nonneg _)]
  have hle : ∫⁻ τ in Icc a b, ENNReal.ofReal ‖toL2 (fun x => ((‖u τ x‖ ^ 4 : ℝ) : ℂ) * u τ x)‖ ≤
      ∫⁻ τ in Icc a b, (ENNReal.ofReal 1 + ∫⁻ x : R3, ENNReal.ofReal (‖u τ x‖ ^ 10)) := by
    refine setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall fun τ hτ => ?_)
    obtain ⟨f, hf⟩ := hsch τ hτ
    have hsq : ‖toL2 (fun x => ((‖u τ x‖ ^ 4 : ℝ) : ℂ) * u τ x)‖ ^ 2 = ∫ x : R3, ‖u τ x‖ ^ 10 := by
      rw [hf]; exact norm_toL2_NL_sq
    have h1 : ‖toL2 (fun x => ((‖u τ x‖ ^ 4 : ℝ) : ℂ) * u τ x)‖ ≤ 1 + ∫ x : R3, ‖u τ x‖ ^ 10 := by
      nlinarith [sq_nonneg (‖toL2 (fun x => ((‖u τ x‖ ^ 4 : ℝ) : ℂ) * u τ x)‖ - 1)]
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [ENNReal.ofReal_add zero_le_one (integral_nonneg fun _ => by positivity)]
    refine add_le_add le_rfl ?_
    have hint10 : Integrable (fun x : R3 => ‖u τ x‖ ^ 10) volume := by
      rw [hf]
      have h := (memLp_schwartz_NL f).norm.integrable_sq
      refine h.congr (Eventually.of_forall fun x => ?_)
      dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; ring
    rw [ofReal_integral_eq_lintegral_ofReal hint10 (Eventually.of_forall fun _ => by positivity)]
  refine lt_of_le_of_lt hle ?_
  rw [lintegral_add_left measurable_const, setLIntegral_const]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Icc_lt_top, lt_top_iff_ne_top.mpr hL10⟩

lemma duhamel_L2_tendsto_g {a b : ℝ} {F : ℝ → R3 → ℂ} {F_L2 : ℝ → L2R3}
    (hcont : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ))
    (hF_int : IntegrableOn F_L2 (Icc a b) volume)
    (hF_ae : ∀ τ ∈ Icc a b, (F_L2 τ : R3 → ℂ) =ᵐ[volume] F τ)
    (ψ : SchwartzMap R3 ℂ) {t₁ t₀ : ℝ} (t : ℝ) (ht₁ : t₁ ∈ Icc a b) (ht₀ : t₀ ∈ Icc a b) :
    Tendsto (fun n : ℕ => ∫ τ in t₁..t₀, duhamelSrc_g F ψ t ((n : ℝ) + 1) τ)
      atTop (𝓝 (inner ℂ (ψ.toLp 2 volume) (schrodL2 t (∫ τ in t₁..t₀, schrodL2 (-τ) (F_L2 τ))))) := by
  have hF_int_t : IntervalIntegrable (fun τ => schrodL2 (-τ) (F_L2 τ)) volume t₁ t₀ :=
    (integrableOn_schrodL2_neg (hF_int.mono_set (Set.uIcc_subset_Icc ht₁ ht₀))).intervalIntegrable
  have hinner_eq : inner ℂ (ψ.toLp 2 volume) (schrodL2 t (∫ τ in t₁..t₀, schrodL2 (-τ) (F_L2 τ))) =
      ∫ τ in t₁..t₀, inner ℂ (schrodL2 (τ - t) (ψ.toLp 2 volume)) (F_L2 τ) := by
    rw [show inner ℂ (ψ.toLp 2 volume) (schrodL2 t (∫ τ in t₁..t₀, schrodL2 (-τ) (F_L2 τ))) = inner ℂ (schrodL2 (-t) (ψ.toLp 2 volume)) (∫ τ in t₁..t₀, schrodL2 (-τ) (F_L2 τ)) by rw [inner_schrodL2, neg_neg],
      show inner ℂ (schrodL2 (-t) (ψ.toLp 2 volume)) (∫ τ in t₁..t₀, schrodL2 (-τ) (F_L2 τ)) =
        (innerSL ℂ (schrodL2 (-t) (ψ.toLp 2 volume))) (∫ τ in t₁..t₀, schrodL2 (-τ) (F_L2 τ)) from rfl,
      ← (innerSL ℂ (schrodL2 (-t) (ψ.toLp 2 volume))).intervalIntegral_comp_comm hF_int_t]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    change inner ℂ (schrodL2 (-t) (ψ.toLp 2 volume)) (schrodL2 (-τ) (F_L2 τ)) = _
    rw [show inner ℂ (schrodL2 (-t) (ψ.toLp 2 volume)) (schrodL2 (-τ) (F_L2 τ)) =
        inner ℂ (schrodL2 τ (schrodL2 (-t) (ψ.toLp 2 volume))) (F_L2 τ) by rw [← inner_schrodL2],
      schrodL2_comp, ← sub_eq_add_neg]
  rw [hinner_eq]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun τ => ‖ψ.toLp 2 volume‖ * ‖F_L2 τ‖)
    (Eventually.of_forall fun n =>
      ((continuousOn_duhamelSrc_g hcont ψ t (Nat.cast_add_one_pos n)).mono
        (Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ht₁ ht₀))).aestronglyMeasurable measurableSet_uIoc)
    (Eventually.of_forall fun n => Eventually.of_forall fun τ hτ => by
      have hτ_icc : τ ∈ Icc a b := Set.uIcc_subset_Icc ht₁ ht₀ (Set.uIoc_subset_uIcc hτ)
      have hφ_m : MemLp (schrodSchwartz ψ (τ - t)) 2 volume :=
        (Lp.memLp (schrodL2 (τ - t) (ψ.toLp 2 volume))).ae_eq (schrodSchwartz_ae_eq ψ (τ - t))
      have hF_m : MemLp (F τ) 2 volume := (Lp.memLp (F_L2 τ)).ae_eq (hF_ae τ hτ_icc)
      have hle : ‖duhamelSrc_g F ψ t ((n : ℝ) + 1) τ‖ ≤ ∫ x : R3, ‖schrodSchwartz ψ (τ - t) x‖ * ‖F τ x‖ := by
        unfold duhamelSrc_g
        refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (hφ_m.norm.integrable_mul hF_m.norm) (Eventually.of_forall fun x => ?_))
        dsimp only; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (cutoffFun_nonneg _ _), Complex.norm_conj]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (cutoffFun_le_one _ _)) (norm_nonneg _)
      refine hle.trans ?_
      have hcs : ∫ x : R3, ‖schrodSchwartz ψ (τ - t) x‖ * ‖F τ x‖ ≤
          ‖schrodL2 (τ - t) (ψ.toLp 2 volume)‖ * ‖F_L2 τ‖ := by
        have h1 : ∫ x : R3, ‖schrodSchwartz ψ (τ - t) x‖ * ‖F τ x‖ =
            ∫ x : R3, ‖(schrodL2 (τ - t) (ψ.toLp 2 volume) : R3 → ℂ) x‖ * ‖(F_L2 τ : R3 → ℂ) x‖ := by
          refine integral_congr_ae ?_
          filter_upwards [schrodSchwartz_ae_eq ψ (τ - t), hF_ae τ hτ_icc] with x hx1 hx2
          rw [hx1, hx2]
        rw [h1]
        have hhh := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
          (Lp.memLp (schrodL2 (τ - t) (ψ.toLp 2 volume))).aestronglyMeasurable.norm.aemeasurable.ennreal_ofReal
          (Lp.memLp (F_L2 τ)).aestronglyMeasurable.norm.aemeasurable.ennreal_ofReal
        have hint_n : Integrable (fun x : R3 => ‖(schrodL2 (τ - t) (ψ.toLp 2 volume) : R3 → ℂ) x‖ * ‖(F_L2 τ : R3 → ℂ) x‖) volume :=
          (Lp.memLp _).norm.integrable_mul (Lp.memLp _).norm
        have hofR : ENNReal.ofReal (∫ x : R3, ‖(schrodL2 (τ - t) (ψ.toLp 2 volume) : R3 → ℂ) x‖ * ‖(F_L2 τ : R3 → ℂ) x‖) ≤
            ENNReal.ofReal (‖schrodL2 (τ - t) (ψ.toLp 2 volume)‖ * ‖F_L2 τ‖) := by
          rw [ofReal_integral_eq_lintegral_ofReal hint_n (Eventually.of_forall fun _ => by positivity)]
          refine (lintegral_mono fun x => by simp [ENNReal.ofReal_mul (norm_nonneg _)]).trans (hhh.trans (le_of_eq ?_))
          rw [ENNReal.ofReal_mul (norm_nonneg _)]
          have hnorm_eq : ∀ v : L2R3, (∫⁻ x : R3, (ENNReal.ofReal ‖(v : R3 → ℂ) x‖) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = ENNReal.ofReal ‖v‖ := fun v => by
            rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top v),
              eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
            simp only [ENNReal.toReal_ofNat]
            congr 1; refine lintegral_congr fun x => by rw [ofReal_norm]
          rw [hnorm_eq, hnorm_eq]
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hofR
      rwa [(schrodL2 (τ - t)).norm_map] at hcs)
    (IntegrableOn.intervalIntegrable ((hF_int.mono_set (Set.uIcc_subset_Icc ht₁ ht₀)).norm.const_mul ‖ψ.toLp 2 volume‖))
    (Eventually.of_forall fun τ hτ => by
      have hτ_icc : τ ∈ Icc a b := Set.uIcc_subset_Icc ht₁ ht₀ (Set.uIoc_subset_uIcc hτ)
      have hφ_m : MemLp (schrodSchwartz ψ (τ - t)) 2 volume :=
        (Lp.memLp (schrodL2 (τ - t) (ψ.toLp 2 volume))).ae_eq (schrodSchwartz_ae_eq ψ (τ - t))
      have hF_m : MemLp (F τ) 2 volume := (Lp.memLp (F_L2 τ)).ae_eq (hF_ae τ hτ_icc)
      have hinner : inner ℂ (schrodL2 (τ - t) (ψ.toLp 2 volume)) (F_L2 τ) =
          ∫ x : R3, starRingEnd ℂ (schrodSchwartz ψ (τ - t) x) * F τ x := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [schrodSchwartz_ae_eq ψ (τ - t), hF_ae τ hτ_icc] with x h1 h2
        rw [h1, h2, RCLike.inner_apply, mul_comm]
      rw [hinner]; unfold duhamelSrc_g
      refine tendsto_integral_of_dominated_convergence (fun x => ‖schrodSchwartz ψ (τ - t) x‖ * ‖F τ x‖)
        (fun n => ((Complex.continuous_ofReal.comp (contDiff_cutoffFun ((n : ℝ) + 1)).continuous).mul
          (Complex.continuous_conj.comp (continuous_schrodSchwartz_x ψ (τ - t)))).aestronglyMeasurable.mul hF_m.aestronglyMeasurable)
        (hφ_m.norm.integrable_mul hF_m.norm)
        (fun n => Eventually.of_forall fun x => by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (cutoffFun_nonneg _ _), Complex.norm_conj]
          exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (cutoffFun_le_one _ _)) (norm_nonneg _))
        (Eventually.of_forall fun x => by
          obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
          have hle : ‖x‖ ≤ (n : ℝ) + 1 := by
            have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
          dsimp only
          rw [cutoffFun_eq_one_of_norm_le (by positivity) hle, Complex.ofReal_one, one_mul]))

end ShortTimePart1


/- ### Short-Time Part 2: `grad_duhamel_construct` (for `∂_k Res u0 ∈ L^{10/7}`) + `res_delta_h_tendsto` -/

section ShortTimePart2

open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace NLSCritical
open scoped ENNReal InnerProductSpace Laplacian ContDiff Topology

/-- Continuity of `v ↦ translateL2 v f` in `L2R3` (proved via density of Schwartz functions). -/
lemma continuous_translateL2_apply (f : L2R3) : Continuous (fun v : R3 => translateL2 v f) := by
  have hsch : ∀ ψ : SchwartzMap R3 ℂ, Continuous (fun v : R3 => translateL2 v (ψ.toLp 2 volume)) := by
    intro ψ
    rw [continuous_iff_continuousAt]
    intro v₀
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hsq : ∀ v : R3, ‖translateL2 v (ψ.toLp 2 volume) - translateL2 v₀ (ψ.toLp 2 volume)‖ ^ 2 =
        ∫ x : R3, ‖ψ (x + v) - ψ (x + v₀)‖ ^ 2 := fun v => by
      have hae : ((translateL2 v (ψ.toLp 2 volume) - translateL2 v₀ (ψ.toLp 2 volume) : L2R3) : R3 → ℂ) =ᵐ[volume]
          fun x => ψ (x + v) - ψ (x + v₀) := by
        filter_upwards [Lp.coeFn_sub (translateL2 v (ψ.toLp 2 volume)) (translateL2 v₀ (ψ.toLp 2 volume)),
          translateL2_ae_eq_of_ae_eq v (ψ.coeFn_toLp 2 volume),
          translateL2_ae_eq_of_ae_eq v₀ (ψ.coeFn_toLp 2 volume)] with x h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]
      have hmem := (Lp.memLp (translateL2 v (ψ.toLp 2 volume) - translateL2 v₀ (ψ.toLp 2 volume))).ae_eq hae
      have h2 : eLpNorm ((translateL2 v (ψ.toLp 2 volume) - translateL2 v₀ (ψ.toLp 2 volume) : L2R3) : R3 → ℂ) 2 volume =
          (∫⁻ x : R3, ENNReal.ofReal (‖ψ (x + v) - ψ (x + v₀)‖ ^ 2)) ^ (1 / 2 : ℝ) := by
        rw [eLpNorm_congr_ae hae, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
        simp only [ENNReal.toReal_ofNat]
        congr 1; refine lintegral_congr fun x => by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), rpow_two]
      rw [Lp.norm_def, ← ENNReal.toReal_pow, h2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one,
        ← ofReal_integral_eq_lintegral_ofReal hmem.norm.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _),
        ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
    -- Dominate on `Metric.closedBall v₀ 1` using Schwartz decay `(1 + ‖x‖)^(-4)`
    obtain ⟨C0, hC0⟩ := ψ.decay' 0 0
    obtain ⟨C4, hC4⟩ := ψ.decay' 4 0
    set M0 := max C0 0
    set M4 := max C4 0
    set R0 : ℝ := ‖v₀‖ + 1
    set Bdom : ℝ := (2 * (M0 + M4) * (1 + R0) ^ 4 * 16) ^ 2
    have hdom_int : Integrable (fun x : R3 => Bdom * (1 + ‖x‖) ^ (-(8 : ℝ))) volume :=
      (integrable_one_add_norm (E := R3) (r := 8) (by simp [finrank_euclideanSpace]; norm_num)).const_mul Bdom
    have hpt_bd : ∀ v ∈ Metric.closedBall v₀ 1, ∀ x : R3, ‖ψ (x + v)‖ ≤ (M0 + M4) * (1 + R0) ^ 4 * 16 * (1 + ‖x‖) ^ (-(4 : ℝ)) := fun v hv x => by
      have hv_le : ‖v‖ ≤ R0 := by
        have h1 : ‖v - v₀‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hv
        have := norm_add_le (v - v₀) v₀; rw [sub_add_cancel] at this; dsimp only [R0]; linarith
      have h0 : ‖ψ (x + v)‖ ≤ M0 := by
        have := hC0 (x + v); simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
        exact this.trans (le_max_left _ _)
      have h4 : ‖x + v‖ ^ 4 * ‖ψ (x + v)‖ ≤ M4 := by
        have := hC4 (x + v); simp only [norm_iteratedFDeriv_zero] at this
        exact this.trans (le_max_left _ _)
      by_cases hx : ‖x‖ ≤ 2 * R0 + 1
      · have h1x : 1 + ‖x‖ ≤ 2 * (1 + R0) := by linarith
        have hinv : (2 * (1 + R0)) ^ (-(4 : ℝ)) ≤ (1 + ‖x‖) ^ (-(4 : ℝ)) :=
          rpow_le_rpow_of_nonpos (by positivity) h1x (by norm_num)
        have h16 : (1 + R0) ^ 4 * 16 * (2 * (1 + R0)) ^ (-(4 : ℝ)) = 1 := by
          rw [rpow_neg (by positivity), rpow_ofNat, mul_pow]
          have : (2 : ℝ) ^ 4 = 16 := by norm_num
          rw [this]; field_simp [show 1 + R0 ≠ 0 by positivity]
        calc ‖ψ (x + v)‖ ≤ M0 := h0
          _ ≤ M0 + M4 := by linarith [le_max_right C4 (0 : ℝ)]
          _ = (M0 + M4) * ((1 + R0) ^ 4 * 16 * (2 * (1 + R0)) ^ (-(4 : ℝ))) := by rw [h16, mul_one]
          _ ≤ (M0 + M4) * ((1 + R0) ^ 4 * 16 * (1 + ‖x‖) ^ (-(4 : ℝ))) := by gcongr
          _ = (M0 + M4) * (1 + R0) ^ 4 * 16 * (1 + ‖x‖) ^ (-(4 : ℝ)) := by ring
      · push_neg at hx
        have hxv : (1 + ‖x‖) / 2 ≤ ‖x + v‖ := by
          have := norm_add_le (x + v) (-v); rw [add_neg_cancel_right, norm_neg] at this; linarith
        have hxv_pos : 0 < ‖x + v‖ := lt_of_lt_of_le (by positivity) hxv
        have hp4 : ((1 + ‖x‖) / 2) ^ 4 ≤ ‖x + v‖ ^ 4 := pow_le_pow_left₀ (by positivity) hxv 4
        have hψ_le : ‖ψ (x + v)‖ ≤ M4 * (16 * (1 + ‖x‖) ^ (-(4 : ℝ))) := by
          have h1 : ((1 + ‖x‖) / 2) ^ 4 * ‖ψ (x + v)‖ ≤ M4 :=
            (mul_le_mul_of_nonneg_right hp4 (norm_nonneg _)).trans h4
          rw [div_pow, show (2 : ℝ) ^ 4 = 16 by norm_num] at h1
          have h2 : (1 + ‖x‖) ^ 4 * ‖ψ (x + v)‖ ≤ 16 * M4 := by linarith
          have h3 := mul_le_mul_of_nonneg_left h2 (rpow_nonneg (by positivity : 0 ≤ 1 + ‖x‖) (-(4 : ℝ)))
          rw [← mul_assoc, ← rpow_natCast (1 + ‖x‖) 4, ← rpow_add (by positivity : 0 < 1 + ‖x‖),
            show -(4 : ℝ) + ((4 : ℕ) : ℝ) = 0 by norm_num, rpow_zero, one_mul] at h3
          linarith
        have hR1 : (1 : ℝ) ≤ (1 + R0) ^ 4 := one_le_pow₀ (by linarith [norm_nonneg v₀])
        calc ‖ψ (x + v)‖ ≤ M4 * (16 * (1 + ‖x‖) ^ (-(4 : ℝ))) := hψ_le
          _ ≤ (M0 + M4) * (16 * (1 + ‖x‖) ^ (-(4 : ℝ))) := by gcongr; linarith [le_max_right C0 (0 : ℝ)]
          _ ≤ (M0 + M4) * (1 + R0) ^ 4 * 16 * (1 + ‖x‖) ^ (-(4 : ℝ)) := by
            have hnn1 : 0 ≤ M0 + M4 := add_nonneg (le_max_right _ _) (le_max_right _ _)
            have hnn2 : 0 ≤ 16 * (1 + ‖x‖) ^ (-(4 : ℝ)) := by positivity
            have h12 : 0 ≤ (M0 + M4) * (16 * (1 + ‖x‖) ^ (-(4 : ℝ))) := mul_nonneg hnn1 hnn2
            calc (M0 + M4) * (16 * (1 + ‖x‖) ^ (-(4 : ℝ)))
                ≤ ((M0 + M4) * (16 * (1 + ‖x‖) ^ (-(4 : ℝ)))) * (1 + R0) ^ 4 := le_mul_of_one_le_right h12 hR1
              _ = (M0 + M4) * (1 + R0) ^ 4 * 16 * (1 + ‖x‖) ^ (-(4 : ℝ)) := by ring
    have hlim_sq : Tendsto (fun v : R3 => ∫ x : R3, ‖ψ (x + v) - ψ (x + v₀)‖ ^ 2) (𝓝 v₀) (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _x : R3, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_integral_filter_of_dominated_convergence (fun x => Bdom * (1 + ‖x‖) ^ (-(8 : ℝ)))
        (Eventually.of_forall fun v => (((ψ.continuous.comp (continuous_id.add continuous_const)).sub
          (ψ.continuous.comp (continuous_id.add continuous_const))).norm.pow 2).aestronglyMeasurable)
        (Filter.eventually_of_mem (Metric.closedBall_mem_nhds v₀ zero_lt_one) fun v hv => Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have h1 := hpt_bd v hv x
          have h2 := hpt_bd v₀ (Metric.mem_closedBall_self zero_le_one) x
          have hsub : ‖ψ (x + v) - ψ (x + v₀)‖ ≤ 2 * (M0 + M4) * (1 + R0) ^ 4 * 16 * (1 + ‖x‖) ^ (-(4 : ℝ)) :=
            (norm_sub_le _ _).trans (by linarith)
          have hsq' := pow_le_pow_left₀ (norm_nonneg _) hsub 2
          refine hsq'.trans (le_of_eq ?_)
          dsimp only [Bdom]
          rw [mul_pow, ← rpow_natCast ((1 + ‖x‖) ^ (-(4 : ℝ))) 2, ← rpow_mul (by positivity)]
          norm_num)
        hdom_int
        (Eventually.of_forall fun x => by
          have hc : Tendsto (fun v : R3 => ψ (x + v) - ψ (x + v₀)) (𝓝 v₀) (𝓝 0) := by
            have h1 : Continuous (fun v : R3 => ψ (x + v)) := ψ.continuous.comp (continuous_const.add continuous_id)
            simpa using (h1.tendsto v₀).sub_const (ψ (x + v₀))
          simpa using (hc.norm).pow 2)
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hlim_sq
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun v => ?_
    dsimp only [Function.comp_apply]; rw [← hsq v, Real.sqrt_sq (norm_nonneg _)]
  -- Extend from Schwartz functions to arbitrary `f : L2R3` by density + uniform isometry!
  rw [Metric.continuous_iff]
  intro v₀ ε hε
  have hdense : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure R3)) :=
    SchwartzMap.denseRange_toLpCLM (by norm_num)
  obtain ⟨ψ, hψ⟩ := Metric.mem_closure_range_iff.mp (hdense f) (ε / 3) (by positivity)
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.mp (hsch ψ) v₀ (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun v hv => ?_⟩
  have h1 := hcont v hv
  rw [dist_eq_norm] at h1 hψ ⊢
  have hiso : ∀ w : R3, ‖translateL2 w f - translateL2 w (ψ.toLp 2 volume)‖ = ‖f - ψ.toLp 2 volume‖ := fun w => by
    rw [← map_sub, (translateL2 w).norm_map]
  have htri : ‖translateL2 v f - translateL2 v₀ f‖ ≤
      ‖translateL2 v f - translateL2 v (ψ.toLp 2 volume)‖ +
      ‖translateL2 v (ψ.toLp 2 volume) - translateL2 v₀ (ψ.toLp 2 volume)‖ +
      ‖translateL2 v₀ (ψ.toLp 2 volume) - translateL2 v₀ f‖ := by
    have t1 := norm_sub_le_norm_sub_add_norm_sub (translateL2 v f) (translateL2 v (ψ.toLp 2 volume)) (translateL2 v₀ (ψ.toLp 2 volume))
    have t2 := norm_sub_le_norm_sub_add_norm_sub (translateL2 v f) (translateL2 v₀ (ψ.toLp 2 volume)) (translateL2 v₀ f)
    linarith
  calc ‖translateL2 v f - translateL2 v₀ f‖
      ≤ ‖translateL2 v f - translateL2 v (ψ.toLp 2 volume)‖ +
        ‖translateL2 v (ψ.toLp 2 volume) - translateL2 v₀ (ψ.toLp 2 volume)‖ +
        ‖translateL2 v₀ (ψ.toLp 2 volume) - translateL2 v₀ f‖ := htri
    _ = ‖f - ψ.toLp 2 volume‖ + ‖translateL2 v (ψ.toLp 2 volume) - translateL2 v₀ (ψ.toLp 2 volume)‖ +
        ‖f - ψ.toLp 2 volume‖ := by rw [hiso v, norm_sub_rev (translateL2 v₀ (ψ.toLp 2 volume)), hiso v₀]
    _ < ε := by
        have hψ' : ‖f - ψ.toLp 2 volume‖ < ε / 3 := by simpa [SchwartzMap.toLpCLM_apply] using hψ
        linarith

end ShortTimePart2

/- ### Short-Time Part 3: `res_contDiff_of_Sc`, `duhamel_delta_h_w_and_Fe`, and `B8_s_finite` -/

section ShortTimePart3

open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace NLSCritical
open scoped ENNReal InnerProductSpace Laplacian ContDiff Topology

/-- Spatial translation of a Schwartz function `x ↦ g (x + h)`. -/
noncomputable def schwartzTranslate (h : R3) (g : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ where
  toFun x := g (x + h)
  smooth' := g.smooth'.comp (contDiff_id.add contDiff_const)
  decay' k n := by
    obtain ⟨C0, hC0⟩ := g.decay' 0 n
    obtain ⟨Ck, hCk⟩ := g.decay' k n
    set M0 := max C0 0
    set Mk := max Ck 0
    refine ⟨(2 : ℝ) ^ k * (Mk + ‖h‖ ^ k * M0), fun x => ?_⟩
    have hder : iteratedFDeriv ℝ n (fun y : R3 => (g : R3 → ℂ) (y + h)) x = iteratedFDeriv ℝ n (g : R3 → ℂ) (x + h) :=
      iteratedFDeriv_comp_add_right n h x
    rw [hder]
    have hxk : ‖x‖ ^ k ≤ (2 : ℝ) ^ k * (‖x + h‖ ^ k + ‖h‖ ^ k) := by
      have htri : ‖x‖ ≤ ‖x + h‖ + ‖h‖ := by
        have := norm_sub_le (x + h) h; rwa [add_sub_cancel_right] at this
      have hmax : ‖x + h‖ + ‖h‖ ≤ 2 * max ‖x + h‖ ‖h‖ := by
        linarith [le_max_left ‖x + h‖ ‖h‖, le_max_right ‖x + h‖ ‖h‖]
      calc ‖x‖ ^ k ≤ (2 * max ‖x + h‖ ‖h‖) ^ k := pow_le_pow_left₀ (norm_nonneg _) (htri.trans hmax) k
        _ = (2 : ℝ) ^ k * (max ‖x + h‖ ‖h‖) ^ k := mul_pow _ _ k
        _ ≤ (2 : ℝ) ^ k * (‖x + h‖ ^ k + ‖h‖ ^ k) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rcases le_total ‖x + h‖ ‖h‖ with hle | hle
            · rw [max_eq_right hle]; linarith [pow_nonneg (norm_nonneg (x + h)) k]
            · rw [max_eq_left hle]; linarith [pow_nonneg (norm_nonneg h) k]
    have h1 : ‖x + h‖ ^ k * ‖iteratedFDeriv ℝ n (g : R3 → ℂ) (x + h)‖ ≤ Mk :=
      (hCk (x + h)).trans (le_max_left _ _)
    have h2 : ‖iteratedFDeriv ℝ n (g : R3 → ℂ) (x + h)‖ ≤ M0 := by
      have := hC0 (x + h); simp only [pow_zero, one_mul] at this
      exact this.trans (le_max_left _ _)
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (g : R3 → ℂ) (x + h)‖
        ≤ ((2 : ℝ) ^ k * (‖x + h‖ ^ k + ‖h‖ ^ k)) * ‖iteratedFDeriv ℝ n (g : R3 → ℂ) (x + h)‖ :=
          mul_le_mul_of_nonneg_right hxk (norm_nonneg _)
      _ = (2 : ℝ) ^ k * (‖x + h‖ ^ k * ‖iteratedFDeriv ℝ n (g : R3 → ℂ) (x + h)‖ +
            ‖h‖ ^ k * ‖iteratedFDeriv ℝ n (g : R3 → ℂ) (x + h)‖) := by ring
      _ ≤ (2 : ℝ) ^ k * (Mk + ‖h‖ ^ k * M0) := by
          refine mul_le_mul_of_nonneg_left (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by positivity))) (by positivity)

/-- Pointwise a.e. norm bound for an `L^2` Bochner integral of translates `∫ θ in 0..1, ∑ k, c k • T_{θ h} (D k)`. -/
lemma ae_norm_integral_translateL2_le (h : R3) (c : Fin 3 → ℂ) (D : Fin 3 → L2R3)
    (Dm : Fin 3 → R3 → ℂ) (hDm_m : ∀ k, Measurable (Dm k)) (hDm_ae : ∀ k, (D k : R3 → ℂ) =ᵐ[volume] Dm k) :
    ∀ᵐ y : R3 ∂volume,
      ENNReal.ofReal ‖((∫ θ in (0 : ℝ)..1, ∑ k : Fin 3, c k • translateL2 (θ • h) (D k) : L2R3) : R3 → ℂ) y‖ ≤
        ∫⁻ θ in Icc (0 : ℝ) 1, ∑ k : Fin 3, ENNReal.ofReal (‖c k‖ * ‖Dm k (y + θ • h)‖) := by
  set V : L2R3 := ∫ θ in (0 : ℝ)..1, ∑ k : Fin 3, c k • translateL2 (θ • h) (D k)
  let H : ℝ → L2R3 := fun θ => ∑ k : Fin 3, c k • translateL2 (θ • h) (D k)
  have hH_cont : Continuous H :=
    continuous_finset_sum _ fun k _ =>
      continuous_const.smul (f := fun _ : ℝ => c k)
        ((continuous_translateL2_apply (D k)).comp ((continuous_id.smul continuous_const) : Continuous (fun θ : ℝ => θ • h)))
  let RHS : R3 → ℝ≥0∞ := fun y => ∫⁻ θ in Icc (0 : ℝ) 1, ∑ k : Fin 3, ENNReal.ofReal (‖c k‖ * ‖Dm k (y + θ • h)‖)
  have hRHS_m : Measurable RHS := by
    have hm : Measurable (fun p : R3 × ℝ => ∑ k : Fin 3, ENNReal.ofReal (‖c k‖ * ‖Dm k (p.1 + p.2 • h)‖)) :=
      Finset.measurable_sum _ fun k _ => (measurable_const.mul ((hDm_m k).comp (measurable_fst.add (measurable_snd.smul_const h))).norm).ennreal_ofReal
    exact hm.lintegral_prod_right' (ν := volume.restrict (Icc (0 : ℝ) 1))
  let Vm : R3 → ℂ := (Lp.memLp V).aestronglyMeasurable.mk V
  have hVm_m : Measurable Vm := (Lp.memLp V).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hVm_ae : (V : R3 → ℂ) =ᵐ[volume] Vm := (Lp.memLp V).aestronglyMeasurable.ae_eq_mk
  -- For any bounded measurable set B, ∫⁻ y in B, ofR ‖Vm y‖ ≤ ∫⁻ y in B, RHS y!
  have hset_le : ∀ B : Set R3, MeasurableSet B → volume B ≠ ⊤ →
      ∫⁻ y in B, ENNReal.ofReal ‖Vm y‖ ≤ ∫⁻ y in B, RHS y := by
    intro B hB hB_fin
    -- Define dual test function φ(y) = 1_B(y) * (if Vm y = 0 then 0 else Vm y / ‖Vm y‖) ∈ L^2
    let sgn : R3 → ℂ := fun y => if Vm y = 0 then 0 else Vm y / (‖Vm y‖ : ℂ)
    let φf : R3 → ℂ := B.indicator sgn
    have hφ_mem : MemLp φf 2 volume := by
      have hsgn_m : Measurable sgn :=
        measurable_const.ite (measurableSet_eq_fun hVm_m measurable_const)
          (hVm_m.div (Complex.continuous_ofReal.measurable.comp hVm_m.norm))
      have hdom : MemLp (B.indicator (fun _ : R3 => (1 : ℝ))) 2 volume :=
        memLp_indicator_const 2 hB (1 : ℝ) (Or.inr hB_fin)
      refine hdom.mono (hsgn_m.indicator hB).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
      dsimp only [φf]
      by_cases hy : y ∈ B
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, norm_one]
        dsimp only [sgn]; split_ifs with h0
        · simp
        · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h0)]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, norm_zero, norm_zero]
    let φ : L2R3 := hφ_mem.toLp φf
    have hφ_ae : (φ : R3 → ℂ) =ᵐ[volume] φf := hφ_mem.coeFn_toLp
    -- inner ℂ φ V = ∫ y in B, ‖Vm y‖
    have hinner_lhs : inner ℂ φ V = ((∫ y in B, ‖Vm y‖ : ℝ) : ℂ) := by
      rw [L2.inner_def]
      have hpt : (fun y : R3 => inner ℂ ((φ : R3 → ℂ) y) ((V : R3 → ℂ) y)) =ᵐ[volume]
          fun y => ((B.indicator (fun y => ‖Vm y‖) y : ℝ) : ℂ) := by
        filter_upwards [hφ_ae, hVm_ae] with y h1 h2
        rw [h1, h2, RCLike.inner_apply]; dsimp only [φf]
        by_cases hy : y ∈ B
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]; dsimp only [sgn]
          split_ifs with h0
          · simp [h0]
          · rw [map_div₀, Complex.conj_ofReal, ← mul_div_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            push_cast; field_simp [show (‖Vm y‖ : ℂ) ≠ 0 by exact_mod_cast norm_ne_zero_iff.mpr h0]
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]; simp
      have hint_B : Integrable (B.indicator (fun y : R3 => ‖Vm y‖)) volume := by
        have h1 := (L2.integrable_inner φ V).congr hpt
        exact (Complex.reCLM.integrable_comp h1).congr (Eventually.of_forall fun y => by simp)
      rw [integral_congr_ae hpt, show (fun y => ((B.indicator (fun y => ‖Vm y‖) y : ℝ) : ℂ)) =
          fun y => Complex.ofRealCLM (B.indicator (fun y => ‖Vm y‖) y) from rfl,
        Complex.ofRealCLM.integral_comp_comm hint_B, integral_indicator hB]
      rfl
    -- inner ℂ φ V = ∫ θ in 0..1, inner ℂ φ (H θ)
    have hinner_rhs : inner ℂ φ V = ∫ θ in (0 : ℝ)..1, inner ℂ φ (H θ) := by
      change (innerSL ℂ φ) (∫ θ in (0 : ℝ)..1, H θ) = _
      exact ((innerSL ℂ φ).intervalIntegral_comp_comm (hH_cont.intervalIntegrable 0 1)).symm
    have hint_B_r : IntegrableOn (fun y : R3 => ‖Vm y‖) B volume := by
      have h1 : Integrable (fun y : R3 => inner ℂ ((φ : R3 → ℂ) y) ((V : R3 → ℂ) y)) volume := L2.integrable_inner φ V
      have hpt : (fun y : R3 => inner ℂ ((φ : R3 → ℂ) y) ((V : R3 → ℂ) y)) =ᵐ[volume]
          fun y => ((B.indicator (fun y => ‖Vm y‖) y : ℝ) : ℂ) := by
        filter_upwards [hφ_ae, hVm_ae] with y h1 h2
        rw [h1, h2, RCLike.inner_apply]; dsimp only [φf]
        by_cases hy : y ∈ B
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]; dsimp only [sgn]
          split_ifs with h0
          · simp [h0]
          · rw [map_div₀, Complex.conj_ofReal, ← mul_div_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            push_cast; field_simp [show (‖Vm y‖ : ℂ) ≠ 0 by exact_mod_cast norm_ne_zero_iff.mpr h0]
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]; simp
      exact (integrable_indicator_iff hB).mp ((Complex.reCLM.integrable_comp (h1.congr hpt)).congr (Eventually.of_forall fun _ => by simp))
    have h_eq_L : ∫⁻ y in B, ENNReal.ofReal ‖Vm y‖ = ENNReal.ofReal ‖inner ℂ φ V‖ := by
      rw [hinner_lhs, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
        ofReal_integral_eq_lintegral_ofReal hint_B_r (Eventually.of_forall fun _ => norm_nonneg _)]
    rw [h_eq_L, hinner_rhs, intervalIntegral.integral_of_le zero_le_one]
    have hcont_i : IntegrableOn (fun θ : ℝ => ‖inner ℂ φ (H θ)‖) (Ioc 0 1) volume :=
      (((innerSL ℂ φ).continuous.comp hH_cont).norm.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal hcont_i (Eventually.of_forall fun _ => norm_nonneg _),
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have hpt_θ : ∀ θ : ℝ, ENNReal.ofReal ‖inner ℂ φ (H θ)‖ ≤
        ∫⁻ y in B, ∑ k : Fin 3, ENNReal.ofReal (‖c k‖ * ‖Dm k (y + θ • h)‖) := fun θ => by
      rw [L2.inner_def]
      refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans ?_
      rw [ofReal_integral_eq_lintegral_ofReal (L2.integrable_inner φ (H θ)).norm (Eventually.of_forall fun _ => norm_nonneg _),
        ← lintegral_indicator hB]
      have hH_ae : ((H θ : L2R3) : R3 → ℂ) =ᵐ[volume] fun y => ∑ k : Fin 3, c k * Dm k (y + θ • h) := by
        let g3 : Fin 3 → L2R3 := fun k => c k • translateL2 (θ • h) (D k)
        have hH_eq : H θ = g3 0 + g3 1 + g3 2 := by dsimp only [H, g3]; rw [Fin.sum_univ_three]
        have hsum_ae : ((H θ : L2R3) : R3 → ℂ) =ᵐ[volume] fun y => (g3 0 : R3 → ℂ) y + (g3 1 : R3 → ℂ) y + (g3 2 : R3 → ℂ) y := by
          rw [hH_eq]
          filter_upwards [Lp.coeFn_add (g3 0 + g3 1) (g3 2), Lp.coeFn_add (g3 0) (g3 1)] with y ha hb
          rw [ha, Pi.add_apply, hb, Pi.add_apply]
        have hk_ae : ∀ k : Fin 3, ((g3 k : L2R3) : R3 → ℂ) =ᵐ[volume] fun y => c k * Dm k (y + θ • h) := fun k => by
          dsimp only [g3]
          filter_upwards [Lp.coeFn_smul (c k) (translateL2 (θ • h) (D k)),
            translateL2_ae_eq_of_ae_eq (θ • h) (hDm_ae k)] with y ha hb
          rw [ha, Pi.smul_apply, smul_eq_mul, hb]
        filter_upwards [hsum_ae, hk_ae 0, hk_ae 1, hk_ae 2] with y hs h0 h1 h2
        rw [hs, Fin.sum_univ_three, h0, h1, h2]
      refine lintegral_mono_ae ?_
      filter_upwards [hφ_ae, hH_ae] with y h1 h2
      rw [h1, h2, RCLike.inner_apply, norm_mul, Complex.norm_conj]; dsimp only [φf]
      by_cases hy : y ∈ B
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
        have hs1 : ‖sgn y‖ ≤ 1 := by
          dsimp only [sgn]; split_ifs with h0
          · simp
          · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h0)]
        have hle1 : ‖∑ k : Fin 3, c k * Dm k (y + θ • h)‖ * ‖sgn y‖ ≤ ∑ k : Fin 3, ‖c k‖ * ‖Dm k (y + θ • h)‖ :=
          (mul_le_of_le_one_right (norm_nonneg _) hs1).trans
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by rw [norm_mul]))
        refine (ENNReal.ofReal_le_ofReal hle1).trans (le_of_eq ?_)
        exact ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, norm_zero, mul_zero, ENNReal.ofReal_zero]
    refine (lintegral_mono hpt_θ).trans (le_of_eq ?_)
    have hm_joint : Measurable (fun p : ℝ × R3 => ∑ k : Fin 3, ENNReal.ofReal (‖c k‖ * ‖Dm k (p.2 + p.1 • h)‖)) :=
      Finset.measurable_sum _ fun k _ => (measurable_const.mul ((hDm_m k).comp (measurable_snd.add (measurable_fst.smul_const h))).norm).ennreal_ofReal
    exact lintegral_lintegral_swap hm_joint.aemeasurable
  -- Deduce Vm y ≤ RHS y a.e. by testing on B_{n, m} := {y | ‖y‖ ≤ n ∧ RHS y + 1/(m+1) ≤ ofR ‖Vm y‖}!
  have hVm_le : ∀ᵐ y : R3 ∂volume, ENNReal.ofReal ‖Vm y‖ ≤ RHS y := by
    have hbad : ∀ n m : ℕ, volume ({y : R3 | ‖y‖ ≤ (n : ℝ)} ∩ {y : R3 | RHS y + ENNReal.ofReal (((m : ℝ) + 1)⁻¹) ≤ ENNReal.ofReal ‖Vm y‖}) = 0 := by
      intro n m
      set B : Set R3 := {y : R3 | ‖y‖ ≤ (n : ℝ)} ∩ {y : R3 | RHS y + ENNReal.ofReal (((m : ℝ) + 1)⁻¹) ≤ ENNReal.ofReal ‖Vm y‖}
      have hB_m : MeasurableSet B :=
        (measurableSet_le continuous_norm.measurable measurable_const).inter
          (measurableSet_le (hRHS_m.add measurable_const) hVm_m.norm.ennreal_ofReal)
      have hB_fin : volume B ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono Set.inter_subset_left) (by
          have : {y : R3 | ‖y‖ ≤ (n : ℝ)} = Metric.closedBall (0 : R3) (n : ℝ) := by
            ext y; simp [Metric.mem_closedBall, dist_zero_right]
          rw [this]; exact measure_closedBall_lt_top)).ne
      have hVm_fin : ∫⁻ y in B, ENNReal.ofReal ‖Vm y‖ ≠ ⊤ := by
        have h1 := (Lp.memLp V).ae_eq hVm_ae
        have h2 : IntegrableOn (fun y => ‖Vm y‖) B volume := by
          have hmemB : MemLp (fun y => ‖Vm y‖) 2 (volume.restrict B) := h1.norm.restrict B
          haveI : IsFiniteMeasure (volume.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hB_fin⟩
          exact hmemB.integrable (by norm_num)
        rw [← ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall fun _ => norm_nonneg _)]
        exact ENNReal.ofReal_ne_top
      have h1 : (∫⁻ y in B, RHS y) + ENNReal.ofReal (((m : ℝ) + 1)⁻¹) * volume B ≤ ∫⁻ y in B, ENNReal.ofReal ‖Vm y‖ := by
        rw [← setLIntegral_const, ← lintegral_add_right _ measurable_const]
        exact setLIntegral_mono_ae' hB_m (Eventually.of_forall fun y hy => hy.2)
      have h2 := h1.trans (hset_le B hB_m hB_fin)
      have hRHS_fin : ∫⁻ y in B, RHS y ≠ ⊤ := by
        have hle : ∫⁻ y in B, RHS y ≤ ∫⁻ y in B, ENNReal.ofReal ‖Vm y‖ :=
          le_trans le_self_add h1
        exact (lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr hVm_fin)).ne
      have h3 : ENNReal.ofReal (((m : ℝ) + 1)⁻¹) * volume B ≤ 0 := by
        have h2' : (∫⁻ y in B, RHS y) + ENNReal.ofReal (((m : ℝ) + 1)⁻¹) * volume B ≤ (∫⁻ y in B, RHS y) + 0 := by simpa using h2
        exact (ENNReal.add_le_add_iff_left hRHS_fin).mp h2'
      have h0 : ENNReal.ofReal (((m : ℝ) + 1)⁻¹) * volume B = 0 := le_antisymm h3 zero_le
      exact (mul_eq_zero.mp h0).resolve_left (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hunion : {y : R3 | ¬ (ENNReal.ofReal ‖Vm y‖ ≤ RHS y)} ⊆
        ⋃ n : ℕ, ⋃ m : ℕ, ({y : R3 | ‖y‖ ≤ (n : ℝ)} ∩ {y : R3 | RHS y + ENNReal.ofReal (((m : ℝ) + 1)⁻¹) ≤ ENNReal.ofReal ‖Vm y‖}) := by
      intro y hy
      simp only [Set.mem_setOf_eq, not_le] at hy
      obtain ⟨n, hn⟩ := exists_nat_ge ‖y‖
      have hRHS_lt : RHS y < ⊤ := lt_of_lt_of_le hy le_top
      have hdiff_pos : 0 < ‖Vm y‖ - (RHS y).toReal := by
        have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hy
        rw [ENNReal.toReal_ofReal (norm_nonneg _)] at this; linarith
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hdiff_pos
      refine Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨m, hn, ?_⟩⟩
      change RHS y + ENNReal.ofReal (((m : ℝ) + 1)⁻¹) ≤ ENNReal.ofReal ‖Vm y‖
      rw [← ENNReal.ofReal_toReal hRHS_lt.ne, ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [one_div] at hm; linarith
    rw [ae_iff]
    exact measure_mono_null hunion (measure_iUnion_null fun n => measure_iUnion_null fun m => hbad n m)
  filter_upwards [hVm_ae, hVm_le] with y h1 h2
  rwa [h1]

lemma contDiff_laplacian_uncurry {u : ℝ → R3 → ℂ} (hu : ContDiff ℝ ∞ (Function.uncurry u)) :
    ContDiff ℝ ∞ (Function.uncurry fun t x => Δ (u t) x) := by
  have heq : (Function.uncurry fun t x => Δ (u t) x) =
      fun p : ℝ × R3 => ∑ j : Fin 3,
        fderiv ℝ (fun q : ℝ × R3 => fderiv ℝ (Function.uncurry u) q ((0 : ℝ), single j (1 : ℝ))) p ((0 : ℝ), single j (1 : ℝ)) := by
    ext ⟨t, x⟩
    dsimp only [Function.uncurry]
    have hu_t : ContDiff ℝ 2 (u t) :=
      (hu.comp (contDiff_const.prodMk contDiff_id)).of_le (WithTop.coe_le_coe.mpr le_top)
    rw [laplacian_eq_sum_second_coord_deriv hu_t x]
    refine Finset.sum_congr rfl fun j _ => ?_
    set v : R3 := single j (1 : ℝ)
    have hd1 : ∀ y : R3, deriv (fun b : ℝ => u t (y + b • v)) 0 =
        fderiv ℝ (Function.uncurry u) (t, y) ((0 : ℝ), v) := fun y => by
      have hline : HasDerivAt (fun b : ℝ => (t, y + b • v)) ((0 : ℝ), v) 0 :=
        (hasDerivAt_const (0 : ℝ) t).prodMk (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y)
      have hfd : HasFDerivAt (Function.uncurry u) (fderiv ℝ (Function.uncurry u) (t, y)) (t, y + (0 : ℝ) • v) := by
        rw [zero_smul, add_zero]; exact (hu.differentiable (by simp) (t, y)).hasFDerivAt
      exact (hfd.comp_hasDerivAt 0 hline).deriv
    simp_rw [hd1]
    have hcd1 : ContDiff ℝ ∞ (fun q : ℝ × R3 => fderiv ℝ (Function.uncurry u) q ((0 : ℝ), v)) :=
      (hu.fderiv_right (by simp)).clm_apply contDiff_const
    have hline : HasDerivAt (fun a : ℝ => (t, x + a • v)) ((0 : ℝ), v) 0 :=
      (hasDerivAt_const (0 : ℝ) t).prodMk (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
    have hfd : HasFDerivAt (fun q : ℝ × R3 => fderiv ℝ (Function.uncurry u) q ((0 : ℝ), v))
        (fderiv ℝ (fun q : ℝ × R3 => fderiv ℝ (Function.uncurry u) q ((0 : ℝ), v)) (t, x)) (t, x + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]; exact (hcd1.differentiable (by simp) (t, x)).hasFDerivAt
    exact (hfd.comp_hasDerivAt 0 hline).deriv
  rw [heq]
  refine ContDiff.sum fun j _ => ?_
  have h1 : ContDiff ℝ ∞ (fun q : ℝ × R3 => fderiv ℝ (Function.uncurry u) q ((0 : ℝ), single j (1 : ℝ))) :=
    (hu.fderiv_right (by simp)).clm_apply contDiff_const
  exact (h1.fderiv_right (by simp)).clm_apply contDiff_const

lemma contDiff_res_of_smooth {u : ℝ → R3 → ℂ} (hu : ContDiff ℝ ∞ (Function.uncurry u)) :
    ContDiff ℝ ∞ (Function.uncurry fun t z =>
      Complex.I * deriv (fun r => u r z) t + Δ (u t) z - ((‖u t z‖ ^ 4 : ℝ) : ℂ) * u t z) := by
  have hdt : (Function.uncurry fun t z => deriv (fun r => u r z) t) =
      fun p : ℝ × R3 => fderiv ℝ (Function.uncurry u) p ((1 : ℝ), (0 : R3)) := by
    ext ⟨t, z⟩
    have hline : HasDerivAt (fun r : ℝ => (r, z)) ((1 : ℝ), (0 : R3)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
    exact ((hu.differentiable (by simp) (t, z)).hasFDerivAt.comp_hasDerivAt t hline).deriv
  have hcd_dt : ContDiff ℝ ∞ (Function.uncurry fun t z => deriv (fun r => u r z) t) := by
    rw [hdt]; exact (hu.fderiv_right (by simp)).clm_apply contDiff_const
  have hcd_nl : ContDiff ℝ ∞ (Function.uncurry fun t z => ((‖u t z‖ ^ 4 : ℝ) : ℂ) * u t z) := by
    have heq : (Function.uncurry fun t z => ((‖u t z‖ ^ 4 : ℝ) : ℂ) * u t z) =
        fun p : ℝ × R3 => (Function.uncurry u p) ^ 3 * (starRingEnd ℂ (Function.uncurry u p)) ^ 2 := by
      ext ⟨t, z⟩; dsimp only [Function.uncurry]
      have h1 : ((‖u t z‖ ^ 2 : ℝ) : ℂ) = u t z * starRingEnd ℂ (u t z) := by
        rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      calc ((‖u t z‖ ^ 4 : ℝ) : ℂ) * u t z = (((‖u t z‖ ^ 2 : ℝ) : ℂ) ^ 2) * u t z := by push_cast; ring
        _ = (u t z * starRingEnd ℂ (u t z)) ^ 2 * u t z := by rw [h1]
        _ = u t z ^ 3 * starRingEnd ℂ (u t z) ^ 2 := by ring
    rw [heq]
    exact (hu.pow 3).mul ((Complex.conjCLE.contDiff.comp hu).pow 2)
  exact ((contDiff_const.mul hcd_dt).add (contDiff_laplacian_uncurry hu)).sub hcd_nl

lemma continuous_grad_res_of_smooth {u : ℝ → R3 → ℂ} (hu : ContDiff ℝ ∞ (Function.uncurry u)) (k : Fin 3) :
    let Res : ℝ → R3 → ℂ := fun t z =>
      Complex.I * deriv (fun r => u r z) t + Δ (u t) z - ((‖u t z‖ ^ 4 : ℝ) : ℂ) * u t z
    Continuous (Function.uncurry fun t y => fderiv ℝ (Res t) y (single k (1 : ℝ))) := by
  dsimp only
  let Res : ℝ → R3 → ℂ := fun t z =>
    Complex.I * deriv (fun r => u r z) t + Δ (u t) z - ((‖u t z‖ ^ 4 : ℝ) : ℂ) * u t z
  have hcd : ContDiff ℝ ∞ (Function.uncurry Res) := contDiff_res_of_smooth hu
  have heq : (Function.uncurry fun t y => fderiv ℝ (Res t) y (single k (1 : ℝ))) =
      fun p : ℝ × R3 => fderiv ℝ (Function.uncurry Res) p ((0 : ℝ), single k (1 : ℝ)) := by
    ext ⟨t, y⟩; dsimp only [Function.uncurry]
    have hline : HasDerivAt (fun a : ℝ => (t, y + a • single k (1 : ℝ))) ((0 : ℝ), single k (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) t).prodMk (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add y)
    have hfd1 : HasFDerivAt (Function.uncurry Res) (fderiv ℝ (Function.uncurry Res) (t, y)) (t, y + (0 : ℝ) • single k (1 : ℝ)) := by
      rw [zero_smul, add_zero]; exact (hcd.differentiable (by simp) (t, y)).hasFDerivAt
    have h1 := (hfd1.comp_hasDerivAt (0 : ℝ) hline).deriv
    have hcd_t : ContDiff ℝ ∞ (Res t) := hcd.comp (contDiff_const.prodMk contDiff_id)
    have hline2 : HasDerivAt (fun a : ℝ => y + a • single k (1 : ℝ)) (single k (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add y
    have hfd2 : HasFDerivAt (Res t) (fderiv ℝ (Res t) y) (y + (0 : ℝ) • single k (1 : ℝ)) := by
      rw [zero_smul, add_zero]; exact (hcd_t.differentiable (by simp) y).hasFDerivAt
    have h2 := (hfd2.comp_hasDerivAt (0 : ℝ) hline2).deriv
    rw [← h2, ← h1]; rfl
  rw [heq]
  exact ((hcd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous

lemma laplacian_sub_c2 {f g : R3 → ℂ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : R3) :
    Δ (fun y => f y - g y) x = Δ f x - Δ g x := by
  rw [laplacian_eq_sum_second_coord_deriv (hf.sub hg) x,
    laplacian_eq_sum_second_coord_deriv hf x, laplacian_eq_sum_second_coord_deriv hg x,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd_inner : ∀ {φ : R3 → ℂ}, ContDiff ℝ 2 φ → ∀ y : R3,
      deriv (fun b : ℝ => φ (y + b • single j (1 : ℝ))) 0 = fderiv ℝ φ y (single j (1 : ℝ)) := fun {φ} hφ y => by
    have hl : HasDerivAt (fun b : ℝ => y + b • single j (1 : ℝ)) (single j (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add y
    have hfd : HasFDerivAt φ (fderiv ℝ φ y) (y + (0 : ℝ) • single j (1 : ℝ)) := by
      rw [zero_smul, add_zero]; exact (hφ.differentiable (by norm_num) y).hasFDerivAt
    exact (hfd.comp_hasDerivAt (0 : ℝ) hl).deriv
  have hsub1 : ∀ a : ℝ, deriv (fun b : ℝ => f (x + a • single j 1 + b • single j 1) - g (x + a • single j 1 + b • single j 1)) 0 =
      deriv (fun b : ℝ => f (x + a • single j 1 + b • single j 1)) 0 -
      deriv (fun b : ℝ => g (x + a • single j 1 + b • single j 1)) 0 := fun a => by
    rw [hd_inner (hf.sub hg), hd_inner hf, hd_inner hg]
    have hfd := fderiv_sub (hf.differentiable (by norm_num) (x + a • single j 1)) (hg.differentiable (by norm_num) (x + a • single j 1))
    change (fderiv ℝ (f - g) (x + a • single j 1)) (single j 1) = _
    rw [hfd, ContinuousLinearMap.sub_apply]
  simp_rw [hsub1]
  have hdf : DifferentiableAt ℝ (fun a : ℝ => deriv (fun b : ℝ => f (x + a • single j 1 + b • single j 1)) 0) 0 := by
    simp_rw [hd_inner hf]
    have h1 : ContDiff ℝ 1 (fun y : R3 => fderiv ℝ f y (single j (1 : ℝ))) :=
      (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    exact (h1.differentiable (by norm_num) (x + (0 : ℝ) • single j 1)).comp (0 : ℝ)
      ((differentiableAt_id.smul_const _).const_add x)
  have hdg : DifferentiableAt ℝ (fun a : ℝ => deriv (fun b : ℝ => g (x + a • single j 1 + b • single j 1)) 0) 0 := by
    simp_rw [hd_inner hg]
    have h1 : ContDiff ℝ 1 (fun y : R3 => fderiv ℝ g y (single j (1 : ℝ))) :=
      (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    exact (h1.differentiable (by norm_num) (x + (0 : ℝ) • single j 1)).comp (0 : ℝ)
      ((differentiableAt_id.smul_const _).const_add x)
  exact (hdf.hasDerivAt.sub hdg.hasDerivAt).deriv

lemma laplacian_translate {g : R3 → ℂ} (hg : ContDiff ℝ 2 g) (h x : R3) :
    Δ (fun y => g (y + h)) x = Δ g (x + h) := by
  have hg_tr : ContDiff ℝ 2 (fun y => g (y + h)) := hg.comp (contDiff_id.add contDiff_const)
  rw [laplacian_eq_sum_second_coord_deriv hg_tr x, laplacian_eq_sum_second_coord_deriv hg (x + h)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : ∀ a : ℝ, deriv (fun b : ℝ => g (x + a • single j 1 + b • single j 1 + h)) 0 =
      deriv (fun b : ℝ => g (x + h + a • single j 1 + b • single j 1)) 0 := fun a => by
    congr 1; ext b; congr 1; abel
  simp_rw [h1]

set_option maxHeartbeats 800000 in
lemma duhamel_Fres_tendsto {a b t₁ t₀ : ℝ} (t : ℝ) (hab : a ≤ b) (ht₁ : t₁ ∈ Icc a b) (ht₀ : t₀ ∈ Icc a b)
    {C_h10 : ℝ} (hCh10_pos : 0 < C_h10)
    (h_h10 : ∀ (T : ℝ), 0 < T → ∀ (φ : SchwartzMap R3 ℂ),
      (∫⁻ t in Icc (-T) T, (L2LrNorm (10 / 3) (schrodL2 t (φ.toLp 2 volume))) ^ (10 / 3 : ℝ)) ^ (1 / (10 / 3 : ℝ)) ≤
        ENNReal.ofReal C_h10 * ENNReal.ofReal ‖φ.toLp 2 volume‖)
    {Res : ℝ → R3 → ℂ} (hRes_cd : ContDiff ℝ ∞ (Function.uncurry Res))
    {G : Fin 3 → ℝ → R3 → ℂ}
    (hG_eq : ∀ k τ y, G k τ y = fderiv ℝ (Res τ) y (single k (1 : ℝ)))
    (hG_cont : ∀ k : Fin 3, Continuous (Function.uncurry (G k)))
    (hGk_fin : ∀ k : Fin 3, (∫⁻ τ in Icc a b, ∫⁻ y : R3, ENNReal.ofReal (‖G k τ y‖ ^ (10 / 7 : ℝ))) ^ (7 / 10 : ℝ) ≠ ⊤)
    {D : Fin 3 → L2R3}
    (hD_weak : ∀ (k : Fin 3) (φ : SchwartzMap R3 ℂ) (v : R3),
      inner ℂ (φ.toLp 2 volume) (translateL2 v (D k)) =
        ∫ τ in t₁..t₀, ∫ x : R3, starRingEnd ℂ (schrodSchwartz φ (τ - t) x) * G k τ (x + v))
    (ψ : SchwartzMap R3 ℂ) (h : R3) :
    let Fres : ℝ → R3 → ℂ := fun τ x => Res τ (x + h) - Res τ x
    Tendsto (fun n : ℕ => ∫ τ in t₁..t₀, duhamelSrc_g Fres ψ t ((n : ℝ) + 1) τ)
      atTop (𝓝 (inner ℂ (ψ.toLp 2 volume)
        (∫ θ in (0 : ℝ)..1, ∑ k : Fin 3, ((h k : ℝ) : ℂ) • translateL2 (θ • h) (D k)))) := by
  dsimp only
  let Fres : ℝ → R3 → ℂ := fun τ x => Res τ (x + h) - Res τ x
  -- FTC: Fres τ x = ∫ θ in 0..1, ∑ k, (h k : ℂ) * G k τ (x + θ • h)
  have hFres_ftc : ∀ (τ : ℝ) (x : R3), Fres τ x =
      ∫ θ in (0 : ℝ)..1, ∑ k : Fin 3, ((h k : ℝ) : ℂ) * G k τ (x + θ • h) := fun τ x => by
    have hR_cd : ContDiff ℝ ∞ (Res τ) := hRes_cd.comp (contDiff_const.prodMk contDiff_id)
    have hder : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => Res τ (x + s • h)) (∑ k : Fin 3, ((h k : ℝ) : ℂ) * G k τ (x + θ • h)) θ := fun θ _ => by
      have hline : HasDerivAt (fun s : ℝ => x + s • h) h θ := by
        simpa using ((hasDerivAt_id θ).smul_const h).const_add x
      have h1 := ((hR_cd.differentiable (by simp)) (x + θ • h)).hasFDerivAt.comp_hasDerivAt θ hline
      have hh_sum : h = ∑ k : Fin 3, h k • single k (1 : ℝ) := by
        rw [Fin.sum_univ_three]; ext i; fin_cases i <;> simp [EuclideanSpace.single_apply]
      have hfd_eq : fderiv ℝ (Res τ) (x + θ • h) h = ∑ k : Fin 3, ((h k : ℝ) : ℂ) * G k τ (x + θ • h) := by
        conv_lhs => arg 2; rw [hh_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, Complex.real_smul]; exact congrArg _ (hG_eq k τ (x + θ • h)).symm
      rwa [hfd_eq] at h1
    have hcont_d : Continuous (fun θ : ℝ => ∑ k : Fin 3, ((h k : ℝ) : ℂ) * G k τ (x + θ • h)) :=
      continuous_finset_sum _ fun k _ => continuous_const.mul
        ((hG_cont k).comp (continuous_const.prodMk (continuous_const.add ((continuous_id.smul continuous_const) : Continuous (fun θ : ℝ => θ • h)))))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont_d.intervalIntegrable 0 1)
    simpa [Fres, one_smul, zero_smul, add_zero] using hftc.symm
  -- Rewrite ∫ τ in t₁..t₀, duhamelSrc_g Fres ψ t (n+1) τ as ∫ θ in 0..1, ∑ k, (h k) * ∫ τ in t₁..t₀, ∫ x, χ_{n+1}(x) * conj(Φ) * G k τ (x + θ • h)
  have hswap_n : ∀ n : ℕ, ∫ τ in t₁..t₀, duhamelSrc_g Fres ψ t ((n : ℝ) + 1) τ =
      ∫ θ in (0 : ℝ)..1, ∑ k : Fin 3, ((h k : ℝ) : ℂ) *
        (∫ τ in t₁..t₀, ∫ x : R3, ((cutoffFun ((n : ℝ) + 1) x : ℝ) : ℂ) *
          starRingEnd ℂ (schrodSchwartz ψ (τ - t) x) * G k τ (x + θ • h)) := fun n => by
    set R : ℝ := (n : ℝ) + 1
    have hR : 0 < R := Nat.cast_add_one_pos n
    let K : ℝ → ℝ → R3 → ℂ := fun θ τ x =>
      ((cutoffFun R x : ℝ) : ℂ) * starRingEnd ℂ (schrodSchwartz ψ (τ - t) x) *
        ∑ k : Fin 3, ((h k : ℝ) : ℂ) * G k τ (x + θ • h)
    have hK_cont : Continuous (fun p : (ℝ × ℝ) × R3 => K p.1.1 p.1.2 p.2) := by
      have hp1 : Continuous (fun p : (ℝ × ℝ) × R3 => p.1) := continuous_fst
      have hp11 : Continuous (fun p : (ℝ × ℝ) × R3 => p.1.1) := continuous_fst.comp hp1
      have hp12 : Continuous (fun p : (ℝ × ℝ) × R3 => p.1.2) := continuous_snd.comp hp1
      have hp2 : Continuous (fun p : (ℝ × ℝ) × R3 => p.2) := continuous_snd
      have h1 : Continuous (fun p : (ℝ × ℝ) × R3 => ((cutoffFun R p.2 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp ((contDiff_cutoffFun R).continuous.comp hp2)
      have h2 : Continuous (fun p : (ℝ × ℝ) × R3 => starRingEnd ℂ (schrodSchwartz ψ (p.1.2 - t) p.2)) := by
        have hgen : ∀ (S : ℝ → R3 → ℂ), Continuous (Function.uncurry S) →
            Continuous (fun p : (ℝ × ℝ) × R3 => starRingEnd ℂ (S (p.1.2 - t) p.2)) := fun S hS =>
          Complex.continuous_conj.comp (hS.comp (by fun_prop : Continuous (fun p : (ℝ × ℝ) × R3 => (p.1.2 - t, p.2))))
        exact hgen (schrodSchwartz ψ) (continuous_schrodSchwartz ψ)
      have hsmul : Continuous (fun p : (ℝ × ℝ) × R3 => p.1.1 • h) :=
        hp11.smul continuous_const
      have harg : Continuous (fun p : (ℝ × ℝ) × R3 => (p.1.2, p.2 + p.1.1 • h)) :=
        hp12.prodMk (hp2.add hsmul)
      have hGk_c : ∀ k : Fin 3, Continuous (fun p : (ℝ × ℝ) × R3 => G k p.1.2 (p.2 + p.1.1 • h)) := fun k => by
        have hgen : ∀ (S : ℝ → R3 → ℂ), Continuous (Function.uncurry S) →
            Continuous (fun p : (ℝ × ℝ) × R3 => S p.1.2 (p.2 + p.1.1 • h)) := fun S hS => hS.comp harg
        exact hgen (G k) (hG_cont k)
      have h3 : Continuous (fun p : (ℝ × ℝ) × R3 => ∑ k : Fin 3, ((h k : ℝ) : ℂ) * G k p.1.2 (p.2 + p.1.1 • h)) := by
        have heq : (fun p : (ℝ × ℝ) × R3 => ∑ k : Fin 3, ((h k : ℝ) : ℂ) * G k p.1.2 (p.2 + p.1.1 • h)) =
            fun p => ((h 0 : ℝ) : ℂ) * G 0 p.1.2 (p.2 + p.1.1 • h) +
              ((h 1 : ℝ) : ℂ) * G 1 p.1.2 (p.2 + p.1.1 • h) +
              ((h 2 : ℝ) : ℂ) * G 2 p.1.2 (p.2 + p.1.1 • h) := by
          ext p; rw [Fin.sum_univ_three]
        rw [heq]
        exact ((continuous_const.mul (hGk_c 0)).add (continuous_const.mul (hGk_c 1))).add (continuous_const.mul (hGk_c 2))
      exact (h1.mul h2).mul h3
    -- First swap ∫ x and ∫ θ for each fixed τ
    have hswap_xθ : ∀ τ ∈ Icc a b, duhamelSrc_g Fres ψ t R τ =
        ∫ θ in (0 : ℝ)..1, ∫ x : R3, K θ τ x := fun τ _ => by
      unfold duhamelSrc_g
      have hpt : ∀ x : R3, ((cutoffFun R x : ℝ) : ℂ) * starRingEnd ℂ (schrodSchwartz ψ (τ - t) x) * Fres τ x =
          ∫ θ in (0 : ℝ)..1, K θ τ x := fun x => by
        rw [hFres_ftc τ x, ← intervalIntegral.integral_const_mul]
      simp_rw [hpt, intervalIntegral.integral_of_le zero_le_one]
      have hK_int : Integrable (fun p : R3 × ℝ => K p.2 τ p.1) (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
        have hc : Continuous (fun p : R3 × ℝ => K p.2 τ p.1) := by
          have hgen : ∀ (F : (ℝ × ℝ) × R3 → ℂ), Continuous F → Continuous (fun p : R3 × ℝ => F ((p.2, τ), p.1)) :=
            fun F hF => hF.comp (by fun_prop : Continuous (fun p : R3 × ℝ => ((p.2, τ), p.1)))
          exact hgen (fun p => K p.1.1 p.1.2 p.2) hK_cont
        have hcomp : IsCompact (Metric.closedBall (0 : R3) (2 * R) ×ˢ Icc (0 : ℝ) 1) :=
          (isCompact_closedBall _ _).prod isCompact_Icc
        obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hc.continuousOn
        have hdom : Integrable ((Metric.closedBall (0 : R3) (2 * R) ×ˢ Ioc (0 : ℝ) 1).indicator (fun _ => max B 0))
            (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
          rw [integrable_indicator_iff (measurableSet_closedBall.prod measurableSet_Ioc)]
          refine integrableOn_const (hs := ?_)
          rw [Measure.prod_prod]
          exact (ENNReal.mul_lt_top measure_closedBall_lt_top (by rw [Measure.restrict_apply measurableSet_Ioc, Set.inter_self]; exact measure_Ioc_lt_top)).ne
        refine hdom.mono' hc.aestronglyMeasurable ?_
        have hae : ∀ᵐ p : R3 × ℝ ∂(volume.prod (volume.restrict (Ioc (0 : ℝ) 1))), p.2 ∈ Ioc (0 : ℝ) 1 :=
          Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
        filter_upwards [hae] with ⟨x, θ⟩ hθ
        by_cases hx : x ∈ Metric.closedBall (0 : R3) (2 * R)
        · rw [Set.indicator_of_mem (show (x, θ) ∈ Metric.closedBall (0 : R3) (2 * R) ×ˢ Ioc (0 : ℝ) 1 from ⟨hx, hθ⟩)]
          exact (hB (x, θ) ⟨hx, Ioc_subset_Icc_self hθ⟩).trans (le_max_left _ _)
        · rw [Set.indicator_of_notMem (fun h => hx h.1)]
          have hgt : 2 * R ≤ ‖x‖ := by
            have : ¬ ‖x‖ ≤ 2 * R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
            linarith
          simp [K, cutoffFun_eq_zero_of_le_norm hR hgt]
      exact integral_integral_swap hK_int
    rw [intervalIntegral.integral_congr fun τ hτ => hswap_xθ τ (Set.uIcc_subset_Icc ht₁ ht₀ hτ)]
    -- Second swap ∫ τ in t₁..t and ∫ θ in 0..1
    have hJ_cont : Continuous (fun p : ℝ × ℝ => ∫ x : R3, K p.1 p.2 x) := by
      have hc1 : ContinuousOn (fun q : (ℝ × ℝ) × R3 => K q.1.1 q.1.2 q.2) Set.univ := hK_cont.continuousOn
      rw [← continuousOn_univ]
      have hbd_all : ∀ (p : ℝ × ℝ), ContinuousAt (fun q : ℝ × ℝ => ∫ x : R3, K q.1 q.2 x) p := fun p => by
        let U : Set (ℝ × ℝ) := Metric.closedBall p 1
        have hcomp : IsCompact (U ×ˢ Metric.closedBall (0 : R3) (2 * R)) :=
          (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
        obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hK_cont.continuousOn
        have hdom_x : Integrable ((Metric.closedBall (0 : R3) (2 * R)).indicator (fun _ : R3 => max B 0)) volume :=
          (integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const (hs := measure_closedBall_lt_top.ne))
        refine continuousAt_of_dominated
          (bound := (Metric.closedBall (0 : R3) (2 * R)).indicator (fun _ : R3 => max B 0))
          (Eventually.of_forall fun q =>
            (fun (F : (ℝ × ℝ) × R3 → ℂ) (hF : Continuous F) =>
              (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable) _ hK_cont)
          (Filter.eventually_of_mem (Metric.closedBall_mem_nhds p zero_lt_one) fun q hq => Eventually.of_forall fun x => by
            by_cases hx : x ∈ Metric.closedBall (0 : R3) (2 * R)
            · rw [Set.indicator_of_mem hx]; exact (hB (q, x) ⟨hq, hx⟩).trans (le_max_left _ _)
            · rw [Set.indicator_of_notMem hx]
              have hgt : 2 * R ≤ ‖x‖ := by
                have : ¬ ‖x‖ ≤ 2 * R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
                linarith
              simp [K, cutoffFun_eq_zero_of_le_norm hR hgt])
          hdom_x
          (Eventually.of_forall fun x =>
            (fun (F : (ℝ × ℝ) × R3 → ℂ) (hF : Continuous F) =>
              (hF.comp (continuous_id.prodMk continuous_const)).continuousAt) _ hK_cont)
      exact continuousOn_of_forall_continuousAt fun p _ => hbd_all p
    have hswap_τθ : ∫ τ in t₁..t₀, ∫ θ in (0 : ℝ)..1, ∫ x : R3, K θ τ x =
        ∫ θ in (0 : ℝ)..1, ∫ τ in t₁..t₀, ∫ x : R3, K θ τ x := by
      have hint_box : Integrable (fun p : ℝ × ℝ => ∫ x : R3, K p.2 p.1 x)
          ((volume.restrict (uIoc t₁ t₀)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
        have hc : Continuous (fun p : ℝ × ℝ => ∫ x : R3, K p.2 p.1 x) :=
          (fun (J : ℝ × ℝ → ℂ) (hJ : Continuous J) => hJ.comp (continuous_snd.prodMk continuous_fst)) _ hJ_cont
        have hcomp : IsCompact (uIcc t₁ t₀ ×ˢ Icc (0 : ℝ) 1) := isCompact_uIcc.prod isCompact_Icc
        obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hc.continuousOn
        have hfin : ((volume.restrict (uIoc t₁ t₀)).prod (volume.restrict (Ioc (0 : ℝ) 1))) Set.univ ≠ ⊤ := by
          rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Measure.restrict_apply_univ]
          exact (ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top).ne
        haveI : IsFiniteMeasure ((volume.restrict (uIoc t₁ t₀)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := ⟨lt_top_iff_ne_top.mpr hfin⟩
        refine (integrable_const (max B 0)).mono' hc.aestronglyMeasurable ?_
        have h1 : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (uIoc t₁ t₀)).prod (volume.restrict (Ioc (0 : ℝ) 1))),
            p.1 ∈ uIoc t₁ t₀ ∧ p.2 ∈ Ioc (0 : ℝ) 1 :=
          (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_uIoc)).and
            (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc))
        filter_upwards [h1] with ⟨τ, θ⟩ ⟨hτ, hθ⟩
        exact (hB (τ, θ) ⟨Set.uIoc_subset_uIcc hτ, Ioc_subset_Icc_self hθ⟩).trans (le_max_left _ _)
      rcases le_total t₁ t₀ with hle | hge
      · simp_rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le zero_le_one]
        rw [Set.uIoc_of_le hle] at hint_box
        exact integral_integral_swap (f := fun τ θ => ∫ x : R3, K θ τ x) hint_box
      · rw [intervalIntegral.integral_of_ge hge]
        simp_rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_ge hge]
        rw [Set.uIoc_of_ge hge] at hint_box
        rw [integral_neg]; congr 1
        exact integral_integral_swap (f := fun τ θ => ∫ x : R3, K θ τ x) hint_box
    rw [hswap_τθ]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    -- Pull ∑ k and (h k) out of ∫ τ and ∫ x
    have hpull_x : ∀ τ : ℝ, ∫ x : R3, K θ τ x =
        ∑ k : Fin 3, ((h k : ℝ) : ℂ) * ∫ x : R3, ((cutoffFun R x : ℝ) : ℂ) *
          starRingEnd ℂ (schrodSchwartz ψ (τ - t) x) * G k τ (x + θ • h) := fun τ => by
      have hfn : (fun x : R3 => K θ τ x) = fun x => ∑ k : Fin 3, ((h k : ℝ) : ℂ) *
          (((cutoffFun R x : ℝ) : ℂ) * starRingEnd ℂ (schrodSchwartz ψ (τ - t) x) * G k τ (x + θ • h)) := by
        ext x; dsimp only [K]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hfn, integral_finset_sum _ fun k _ => by
        have hc : Continuous (fun x : R3 => ((h k : ℝ) : ℂ) *
            (((cutoffFun R x : ℝ) : ℂ) * starRingEnd ℂ (schrodSchwartz ψ (τ - t) x) * G k τ (x + θ • h))) :=
          continuous_const.mul (((Complex.continuous_ofReal.comp (contDiff_cutoffFun R).continuous).mul
            (Complex.continuous_conj.comp (continuous_schrodSchwartz_x ψ (τ - t)))).mul
            ((hG_cont k).comp (continuous_const.prodMk (continuous_id.add continuous_const))))
        have hsupp : HasCompactSupport (fun x : R3 => ((h k : ℝ) : ℂ) *
            (((cutoffFun R x : ℝ) : ℂ) * starRingEnd ℂ (schrodSchwartz ψ (τ - t) x) * G k τ (x + θ • h))) :=
          ((((hasCompactSupport_cutoffFun hR).comp_left Complex.ofReal_zero).mul_right).mul_right).mul_left
        exact hc.integrable_of_hasCompactSupport hsupp]
      refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _
    simp_rw [hpull_x]
    rw [intervalIntegral.integral_finset_sum fun k _ => by
      have hc : ContinuousOn (fun τ : ℝ => ∫ x : R3, ((cutoffFun R x : ℝ) : ℂ) *
          starRingEnd ℂ (schrodSchwartz ψ (τ - t) x) * G k τ (x + θ • h)) (uIcc t₁ t₀) := by
        have hG_sh : ContinuousOn (Function.uncurry (fun τ x => G k τ (x + θ • h))) (Icc a b ×ˢ univ) :=
          ((hG_cont k).comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).continuousOn
        exact (continuousOn_duhamelSrc_g hG_sh ψ t hR).mono (Set.uIcc_subset_Icc ht₁ ht₀)
      exact (hc.const_mul _).intervalIntegrable]
    refine Finset.sum_congr rfl fun k _ => intervalIntegral.integral_const_mul _ _
  -- Now pass to limit n → ∞ inside ∫ θ in 0..1 using uniform Hölder (10/3, 10/7) constant bound!
  set T0 : ℝ := max |a - t| |b - t| + 1
  have hT0 : 0 < T0 := by dsimp only [T0]; positivity
  have hΦ_L103 : (∫⁻ τ in Icc a b, ∫⁻ x : R3, ENNReal.ofReal (‖schrodSchwartz ψ (τ - t) x‖ ^ (10 / 3 : ℝ))) ^ (3 / 10 : ℝ) ≤
      ENNReal.ofReal (C_h10 * ‖ψ.toLp 2 volume‖) := by
    have h1 := h_h10 T0 hT0 ψ
    rw [show (1 : ℝ) / (10 / 3) = 3 / 10 by norm_num, ← ENNReal.ofReal_mul hCh10_pos.le] at h1
    refine (ENNReal.rpow_le_rpow ?_ (by norm_num)).trans h1
    have hsub : Icc (a - t) (b - t) ⊆ Icc (-T0) T0 := fun σ hσ => by
      dsimp only [T0]
      have h1' : -(max |a - t| |b - t|) ≤ a - t := by
        have := le_max_left |a - t| |b - t|; linarith [neg_abs_le (a - t)]
      have h2' : b - t ≤ max |a - t| |b - t| := (le_abs_self _).trans (le_max_right _ _)
      exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    have hsh : ∫⁻ τ in Icc a b, ∫⁻ x : R3, ENNReal.ofReal (‖schrodSchwartz ψ (τ - t) x‖ ^ (10 / 3 : ℝ)) =
        ∫⁻ σ in Icc (a - t) (b - t), ∫⁻ x : R3, ENNReal.ofReal (‖schrodSchwartz ψ σ x‖ ^ (10 / 3 : ℝ)) := by
      rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc, ← lintegral_add_right_eq_self _ t]
      refine lintegral_congr fun σ => ?_
      by_cases hσ : σ ∈ Icc (a - t) (b - t)
      · have hσt : σ + t ∈ Icc a b := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
        rw [Set.indicator_of_mem hσt, Set.indicator_of_mem hσ, add_sub_cancel_right]
      · have hσt : σ + t ∉ Icc a b := fun h => hσ ⟨by linarith [h.1], by linarith [h.2]⟩
        rw [Set.indicator_of_notMem hσt, Set.indicator_of_notMem hσ]
    rw [hsh]
    refine (setLIntegral_congr_fun measurableSet_Icc fun σ _ => ?_).le.trans (lintegral_mono_set hsub)
    rw [L2LrNorm_eq_of_ae_eq (schrodSchwartz_ae_eq ψ σ), ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one]
  let μp : Measure (ℝ × R3) := (volume.restrict (Icc a b)).prod volume
  have hdom_k : ∀ (k : Fin 3) (θ : ℝ),
      Integrable (fun p : ℝ × R3 => ‖schrodSchwartz ψ (p.1 - t) p.2‖ * ‖G k p.1 (p.2 + θ • h)‖) μp ∧
      ∫ p : ℝ × R3, ‖schrodSchwartz ψ (p.1 - t) p.2‖ * ‖G k p.1 (p.2 + θ • h)‖ ∂μp ≤
        C_h10 * ‖ψ.toLp 2 volume‖ *
          ((∫⁻ τ in Icc a b, ∫⁻ y : R3, ENNReal.ofReal (‖G k τ y‖ ^ (10 / 7 : ℝ))) ^ (7 / 10 : ℝ)).toReal := by
    intro k θ
    have hcont_p : Continuous (fun p : ℝ × R3 => ‖schrodSchwartz ψ (p.1 - t) p.2‖ * ‖G k p.1 (p.2 + θ • h)‖) :=
      ((continuous_schrodSchwartz ψ).comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)).norm.mul
        ((hG_cont k).comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).norm
    have hconj : ((10 / 3 : ℝ)).HolderConjugate (10 / 7 : ℝ) := by rw [Real.holderConjugate_iff]; norm_num
    have hφ_am : AEMeasurable (fun p : ℝ × R3 => ENNReal.ofReal ‖schrodSchwartz ψ (p.1 - t) p.2‖) μp :=
      ((continuous_schrodSchwartz ψ).comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)).norm.measurable.ennreal_ofReal.aemeasurable
    have hG_am : AEMeasurable (fun p : ℝ × R3 => ENNReal.ofReal ‖G k p.1 (p.2 + θ • h)‖) μp :=
      ((hG_cont k).comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).norm.measurable.ennreal_ofReal.aemeasurable
    have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq μp hconj hφ_am hG_am
    have h1_eq : (∫⁻ p : ℝ × R3, (ENNReal.ofReal ‖schrodSchwartz ψ (p.1 - t) p.2‖) ^ (10 / 3 : ℝ) ∂μp) ^ (1 / (10 / 3 : ℝ)) =
        (∫⁻ τ in Icc a b, ∫⁻ x : R3, ENNReal.ofReal (‖schrodSchwartz ψ (τ - t) x‖ ^ (10 / 3 : ℝ))) ^ (3 / 10 : ℝ) := by
      rw [show (1 : ℝ) / (10 / 3) = 3 / 10 by norm_num, lintegral_prod _ (hφ_am.pow_const _)]
      congr 1; exact lintegral_congr fun τ => lintegral_congr fun x => ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)
    have h2_eq : (∫⁻ p : ℝ × R3, (ENNReal.ofReal ‖G k p.1 (p.2 + θ • h)‖) ^ (10 / 7 : ℝ) ∂μp) ^ (1 / (10 / 7 : ℝ)) =
        (∫⁻ τ in Icc a b, ∫⁻ y : R3, ENNReal.ofReal (‖G k τ y‖ ^ (10 / 7 : ℝ))) ^ (7 / 10 : ℝ) := by
      rw [show (1 : ℝ) / (10 / 7) = 7 / 10 by norm_num, lintegral_prod _ (hG_am.pow_const _)]
      congr 1; refine lintegral_congr fun τ => ?_
      have hfn : (fun x : R3 => (ENNReal.ofReal ‖G k τ (x + θ • h)‖) ^ (10 / 7 : ℝ)) =
          fun x => ENNReal.ofReal (‖G k τ (x + θ • h)‖ ^ (10 / 7 : ℝ)) := by
        ext x; exact ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)
      rw [hfn]; exact lintegral_add_right_eq_self (fun y => ENNReal.ofReal (‖G k τ y‖ ^ (10 / 7 : ℝ))) (θ • h)
    have hle_e : ∫⁻ p : ℝ × R3, ENNReal.ofReal (‖schrodSchwartz ψ (p.1 - t) p.2‖ * ‖G k p.1 (p.2 + θ • h)‖) ∂μp ≤
        ENNReal.ofReal (C_h10 * ‖ψ.toLp 2 volume‖) *
          (∫⁻ τ in Icc a b, ∫⁻ y : R3, ENNReal.ofReal (‖G k τ y‖ ^ (10 / 7 : ℝ))) ^ (7 / 10 : ℝ) := by
      refine (lintegral_mono fun p => by simp [ENNReal.ofReal_mul (norm_nonneg _)]).trans (hh.trans ?_)
      rw [h1_eq, h2_eq]; exact mul_le_mul' hΦ_L103 le_rfl
    have hint : Integrable (fun p : ℝ × R3 => ‖schrodSchwartz ψ (p.1 - t) p.2‖ * ‖G k p.1 (p.2 + θ • h)‖) μp := by
      refine ⟨hcont_p.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => by positivity)]
      exact lt_of_le_of_lt hle_e (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr (hGk_fin k)))
    refine ⟨hint, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ C_h10 * ‖ψ.toLp 2 volume‖ *
        ((∫⁻ τ in Icc a b, ∫⁻ y : R3, ENNReal.ofReal (‖G k τ y‖ ^ (10 / 7 : ℝ))) ^ (7 / 10 : ℝ)).toReal),
      ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (hGk_fin k)]
    exact hle_e
  -- Outer DCT in θ ∈ [0, 1] with constant bound!
  set B_θ : ℝ := ∑ k : Fin 3, |h k| * (C_h10 * ‖ψ.toLp 2 volume‖ *
    ((∫⁻ τ in Icc a b, ∫⁻ y : R3, ENNReal.ofReal (‖G k τ y‖ ^ (10 / 7 : ℝ))) ^ (7 / 10 : ℝ)).toReal)
  have hcomm_inner : inner ℂ (ψ.toLp 2 volume)
        (∫ θ in (0 : ℝ)..1, ∑ k : Fin 3, ((h k : ℝ) : ℂ) • translateL2 (θ • h) (D k)) =
      ∫ θ in (0 : ℝ)..1, ∑ k : Fin 3, ((h k : ℝ) : ℂ) * inner ℂ (ψ.toLp 2 volume) (translateL2 (θ • h) (D k)) := by
    have hH_c : Continuous (fun θ : ℝ => ∑ k : Fin 3, ((h k : ℝ) : ℂ) • translateL2 (θ • h) (D k)) :=
      continuous_finset_sum _ fun k _ =>
        continuous_const.smul (f := fun _ : ℝ => ((h k : ℝ) : ℂ))
          ((continuous_translateL2_apply (D k)).comp ((continuous_id.smul continuous_const) : Continuous (fun θ : ℝ => θ • h)))
    change (innerSL ℂ (ψ.toLp 2 volume)) (∫ θ in (0 : ℝ)..1, _) = _
    rw [← (innerSL ℂ (ψ.toLp 2 volume)).intervalIntegral_comp_comm (hH_c.intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    change inner ℂ (ψ.toLp 2 volume) (∑ k : Fin 3, ((h k : ℝ) : ℂ) • translateL2 (θ • h) (D k)) = _
    rw [inner_sum]; refine Finset.sum_congr rfl fun k _ => inner_smul_right _ _ _
  rw [hcomm_inner]
  refine (intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B_θ)
    (Eventually.of_forall fun n => by
      have hc : Continuous (fun θ : ℝ => ∑ k : Fin 3, ((h k : ℝ) : ℂ) *
          (∫ τ in t₁..t₀, ∫ x : R3, ((cutoffFun ((n : ℝ) + 1) x : ℝ) : ℂ) *
            starRingEnd ℂ (schrodSchwartz ψ (τ - t) x) * G k τ (x + θ • h))) := by
        set R : ℝ := (n : ℝ) + 1
        have hR : 0 < R := Nat.cast_add_one_pos n
        refine continuous_finset_sum _ fun k _ => continuous_const.mul ?_
        have hinner_c : Continuous (fun p : ℝ × ℝ => ∫ x : R3, ((cutoffFun R x : ℝ) : ℂ) *
            starRingEnd ℂ (schrodSchwartz ψ (p.2 - t) x) * G k p.2 (x + p.1 • h)) := by
          have hkc : Continuous (fun q : (ℝ × ℝ) × R3 => ((cutoffFun R q.2 : ℝ) : ℂ) *
              starRingEnd ℂ (schrodSchwartz ψ (q.1.2 - t) q.2) * G k q.1.2 (q.2 + q.1.1 • h)) :=
            ((Complex.continuous_ofReal.comp ((contDiff_cutoffFun R).continuous.comp continuous_snd)).mul
              (Complex.continuous_conj.comp ((continuous_schrodSchwartz ψ).comp
                ((continuous_snd.comp continuous_fst |>.sub continuous_const).prodMk continuous_snd)))).mul
              ((hG_cont k).comp
                ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.add ((continuous_fst.comp continuous_fst).smul continuous_const))))
          rw [continuous_iff_continuousAt]
          intro p
          have hcomp : IsCompact (Metric.closedBall p 1 ×ˢ Metric.closedBall (0 : R3) (2 * R)) :=
            (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
          obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hkc.continuousOn
          have hdom_x : Integrable ((Metric.closedBall (0 : R3) (2 * R)).indicator (fun _ : R3 => max B 0)) volume :=
            (integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const (hs := measure_closedBall_lt_top.ne))
          refine continuousAt_of_dominated
            (bound := (Metric.closedBall (0 : R3) (2 * R)).indicator (fun _ : R3 => max B 0))
            (Eventually.of_forall fun q => (hkc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
            (Filter.eventually_of_mem (Metric.closedBall_mem_nhds p zero_lt_one) fun q hq => Eventually.of_forall fun x => by
              by_cases hx : x ∈ Metric.closedBall (0 : R3) (2 * R)
              · rw [Set.indicator_of_mem hx]; exact (hB (q, x) ⟨hq, hx⟩).trans (le_max_left _ _)
              · rw [Set.indicator_of_notMem hx]
                have hgt : 2 * R ≤ ‖x‖ := by
                  have : ¬ ‖x‖ ≤ 2 * R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
                  linarith
                simp [cutoffFun_eq_zero_of_le_norm hR hgt])
            hdom_x
            (Eventually.of_forall fun x => (hkc.comp (continuous_id.prodMk continuous_const)).continuousAt)
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hinner_c t₁ t₀
      exact hc.aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall fun θ _ => by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have ⟨hdom_int, hdom_le⟩ := hdom_k k θ
      have hsub_u : uIoc t₁ t₀ ⊆ Icc a b := Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ht₁ ht₀)
      have hdom_τ : IntegrableOn (fun τ => ∫ x : R3, ‖schrodSchwartz ψ (τ - t) x‖ * ‖G k τ (x + θ • h)‖) (Icc a b) volume :=
        hdom_int.integral_prod_left
      have hdom_x : ∀ᵐ τ ∂(volume.restrict (Icc a b)),
          Integrable (fun x : R3 => ‖schrodSchwartz ψ (τ - t) x‖ * ‖G k τ (x + θ • h)‖) volume :=
        hdom_int.prod_right_ae
      have hbd_int : ‖∫ τ in t₁..t₀, ∫ x : R3, ((cutoffFun ((n : ℝ) + 1) x : ℝ) : ℂ) *
            starRingEnd ℂ (schrodSchwartz ψ (τ - t) x) * G k τ (x + θ • h)‖ ≤
          ∫ τ in Icc a b, ∫ x : R3, ‖schrodSchwartz ψ (τ - t) x‖ * ‖G k τ (x + θ • h)‖ := by
        have h1 : ‖∫ τ in t₁..t₀, ∫ x : R3, ((cutoffFun ((n : ℝ) + 1) x : ℝ) : ℂ) *
              starRingEnd ℂ (schrodSchwartz ψ (τ - t) x) * G k τ (x + θ • h)‖ ≤
            ∫ τ in uIoc t₁ t₀, ‖∫ x : R3, ((cutoffFun ((n : ℝ) + 1) x : ℝ) : ℂ) *
              starRingEnd ℂ (schrodSchwartz ψ (τ - t) x) * G k τ (x + θ • h)‖ := by
          rcases le_total t₁ t₀ with hle | hge
          · rw [intervalIntegral.integral_of_le hle, Set.uIoc_of_le hle]; exact norm_integral_le_integral_norm _
          · rw [intervalIntegral.integral_of_ge hge, Set.uIoc_of_ge hge, norm_neg]; exact norm_integral_le_integral_norm _
        refine h1.trans ((integral_mono_ae (by
          refine (hdom_τ.mono_set hsub_u).mono' ?_ ((ae_restrict_of_ae_restrict_of_subset hsub_u hdom_x).mono fun τ hτ_x => ?_)
          · have hG_sh : ContinuousOn (Function.uncurry (fun τ x => G k τ (x + θ • h))) (Icc a b ×ˢ univ) :=
              ((hG_cont k).comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).continuousOn
            have hc : ContinuousOn (fun τ => ∫ x : R3, ((cutoffFun ((n : ℝ) + 1) x : ℝ) : ℂ) *
                starRingEnd ℂ (schrodSchwartz ψ (τ - t) x) * G k τ (x + θ • h)) (Icc a b) :=
              continuousOn_duhamelSrc_g hG_sh ψ t (Nat.cast_add_one_pos n)
            exact (hc.mono hsub_u).norm.aestronglyMeasurable measurableSet_uIoc
          · rw [Real.norm_of_nonneg (norm_nonneg _)]
            refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => by dsimp only; exact norm_nonneg _) hτ_x
              (Eventually.of_forall fun x => ?_))
            dsimp only
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (cutoffFun_nonneg _ _), Complex.norm_conj]
            exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (cutoffFun_le_one _ _)) (norm_nonneg _))
          (hdom_τ.mono_set hsub_u) ((ae_restrict_of_ae_restrict_of_subset hsub_u hdom_x).mono fun τ hτ_x => by
            refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => by dsimp only; exact norm_nonneg _) hτ_x
              (Eventually.of_forall fun x => ?_))
            dsimp only
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (cutoffFun_nonneg _ _), Complex.norm_conj]
            exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (cutoffFun_le_one _ _)) (norm_nonneg _))).trans
          (setIntegral_mono_set hdom_τ (Eventually.of_forall fun _ => integral_nonneg fun _ => by positivity)
            (Eventually.of_forall hsub_u)))
      refine hbd_int.trans ?_
      rwa [← integral_prod _ hdom_int])
    intervalIntegrable_const
    (Eventually.of_forall fun θ _ => by
      refine tendsto_finset_sum _ fun k _ => Tendsto.const_mul _ ?_
      rw [hD_weak k ψ (θ • h)]
      have ⟨hdom_int, _⟩ := hdom_k k θ
      have hsub_u : uIoc t₁ t₀ ⊆ Icc a b := Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ht₁ ht₀)
      have hdom_τ : IntegrableOn (fun τ => ∫ x : R3, ‖schrodSchwartz ψ (τ - t) x‖ * ‖G k τ (x + θ • h)‖) (Icc a b) volume :=
        hdom_int.integral_prod_left
      have hdom_x : ∀ᵐ τ ∂(volume.restrict (Icc a b)),
          Integrable (fun x : R3 => ‖schrodSchwartz ψ (τ - t) x‖ * ‖G k τ (x + θ • h)‖) volume :=
        hdom_int.prod_right_ae
      have hdom_x' : ∀ᵐ τ ∂volume, τ ∈ uIoc t₁ t₀ →
          Integrable (fun x : R3 => ‖schrodSchwartz ψ (τ - t) x‖ * ‖G k τ (x + θ • h)‖) volume :=
        (ae_restrict_iff' measurableSet_uIoc).mp (ae_restrict_of_ae_restrict_of_subset hsub_u hdom_x)
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun τ => ∫ x : R3, ‖schrodSchwartz ψ (τ - t) x‖ * ‖G k τ (x + θ • h)‖)
        (Eventually.of_forall fun n => by
          have hG_sh : ContinuousOn (Function.uncurry (fun τ x => G k τ (x + θ • h))) (Icc a b ×ˢ univ) :=
            ((hG_cont k).comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).continuousOn
          exact ((continuousOn_duhamelSrc_g hG_sh ψ t (Nat.cast_add_one_pos n)).mono
            hsub_u).aestronglyMeasurable measurableSet_uIoc)
        (Eventually.of_forall fun n => hdom_x'.mono fun τ hτ hmem => by
          have hτ_x := hτ hmem
          refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hτ_x
            (Eventually.of_forall fun x => ?_))
          change ‖((cutoffFun ((n : ℝ) + 1) x : ℝ) : ℂ) * starRingEnd ℂ (schrodSchwartz ψ (τ - t) x) * G k τ (x + θ • h)‖ ≤ _
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (cutoffFun_nonneg _ _), Complex.norm_conj]
          exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (cutoffFun_le_one _ _)) (norm_nonneg _))
        (hdom_τ.mono_set (Set.uIcc_subset_Icc ht₁ ht₀)).intervalIntegrable
        (hdom_x'.mono fun τ hτ hmem => by
          have hτ_x := hτ hmem
          refine tendsto_integral_of_dominated_convergence (fun x => ‖schrodSchwartz ψ (τ - t) x‖ * ‖G k τ (x + θ • h)‖)
            (fun n => show AEStronglyMeasurable (fun x : R3 => ((cutoffFun ((n : ℝ) + 1) x : ℝ) : ℂ) *
                starRingEnd ℂ (schrodSchwartz ψ (τ - t) x) * G k τ (x + θ • h)) volume from
              (((Complex.continuous_ofReal.comp (contDiff_cutoffFun _).continuous).mul
                (Complex.continuous_conj.comp (continuous_schrodSchwartz_x ψ (τ - t)))).mul
                ((hG_cont k).comp (continuous_const.prodMk (continuous_id.add continuous_const)))).aestronglyMeasurable)
            hτ_x
            (fun n => Eventually.of_forall fun x => by
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (cutoffFun_nonneg _ _), Complex.norm_conj]
              exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (cutoffFun_le_one _ _)) (norm_nonneg _))
            (Eventually.of_forall fun x => by
              obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
              refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
              have hle : ‖x‖ ≤ (n : ℝ) + 1 := by
                have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
                linarith
              dsimp only; rw [cutoffFun_eq_one_of_norm_le (by positivity) hle, Complex.ofReal_one, one_mul])))).congr
    fun n => (hswap_n n).symm

end ShortTimePart3

/- ### Short-Time Part 6: `schwartzNL`, `nd_pointwise_ae_eq_Nduh`, and `grad_L8_L12_5_and_kin_bound` -/

section ShortTimePart6

open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace NLSCritical
open scoped ENNReal InnerProductSpace Laplacian ContDiff Topology

/-- Product of two Schwartz functions `R3 → ℂ` via `bilinLeftCLM`. -/
noncomputable def schwartzMul (f g : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ) g.hasTemperateGrowth f

lemma schwartzMul_apply (f g : SchwartzMap R3 ℂ) (x : R3) : schwartzMul f g x = f x * g x := rfl

/-- Quintic nonlinearity `x ↦ (‖f x‖ ^ 4 : ℝ) * f x` of a Schwartz function is Schwartz. -/
noncomputable def schwartzNL (f : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
  let fc : SchwartzMap R3 ℂ := (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap) f
  schwartzMul (schwartzMul (schwartzMul f f) f) (schwartzMul fc fc)

lemma schwartzNL_apply (f : SchwartzMap R3 ℂ) (x : R3) :
    schwartzNL f x = ((‖f x‖ ^ 4 : ℝ) : ℂ) * f x := by
  dsimp only [schwartzNL, schwartzMul_apply]
  change ((f x * f x) * f x) * (starRingEnd ℂ (f x) * starRingEnd ℂ (f x)) = _
  have h1 : f x * starRingEnd ℂ (f x) = ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc ((f x * f x) * f x) * (starRingEnd ℂ (f x) * starRingEnd ℂ (f x))
      = (f x * starRingEnd ℂ (f x)) ^ 2 * f x := by ring
    _ = (((‖f x‖ ^ 2 : ℝ) : ℂ) ^ 2) * f x := by rw [h1]
    _ = ((‖f x‖ ^ 4 : ℝ) : ℂ) * f x := by push_cast; ring

set_option maxHeartbeats 800000 in
/-- The pointwise nonlinear Duhamel integral `z ↦ -I * ∫ τ in t₁..t₂, U (t - τ) (NL(u1 τ) - NL(u0 τ)) z`
agrees a.e. with the `L^2` Bochner integral `-I • schrodL2 t (∫ τ in t₁..t₂, schrodL2 (-τ) (NdiffL2 τ))`. -/
lemma nd_pointwise_ae_eq_Nduh {a b t₁ t₂ : ℝ} (hab : a ≤ b) (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) (t : ℝ)
    {u1 u0 : ℝ → R3 → ℂ}
    (hu1_c : ContinuousOn (Function.uncurry u1) (Icc a b ×ˢ univ))
    (hu0_c : ContinuousOn (Function.uncurry u0) (Icc a b ×ˢ univ))
    (hu1_s : ∀ τ ∈ Icc a b, ∃ f : SchwartzMap R3 ℂ, u1 τ = f)
    (hu0_s : ∀ τ ∈ Icc a b, ∃ f : SchwartzMap R3 ℂ, u0 τ = f)
    {NdiffL2 : ℝ → L2R3} (hN_int : IntegrableOn NdiffL2 (Icc a b) volume)
    (hN_ae : ∀ τ ∈ Icc a b, (NdiffL2 τ : R3 → ℂ) =ᵐ[volume] fun x =>
      ((‖u1 τ x‖ ^ 4 : ℝ) : ℂ) * u1 τ x - ((‖u0 τ x‖ ^ 4 : ℝ) : ℂ) * u0 τ x) :
    (fun z : R3 => -Complex.I * ∫ τ in t₁..t₂,
        fourierInv (fun ξ => Complex.exp (((-(4 * π ^ 2 * (t - τ) * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I) *
          fourier (fun y => ((‖u1 τ y‖ ^ 4 : ℝ) : ℂ) * u1 τ y - ((‖u0 τ y‖ ^ 4 : ℝ) : ℂ) * u0 τ y) ξ) z) =ᵐ[volume]
      ((-Complex.I • schrodL2 t (∫ τ in t₁..t₂, schrodL2 (-τ) (NdiffL2 τ)) : L2R3) : R3 → ℂ) := by
  let Ndiff : ℝ → R3 → ℂ := fun τ y => ((‖u1 τ y‖ ^ 4 : ℝ) : ℂ) * u1 τ y - ((‖u0 τ y‖ ^ 4 : ℝ) : ℂ) * u0 τ y
  let Ut : ℝ → R3 → ℂ := fun τ z =>
    fourierInv (fun ξ => Complex.exp (((-(4 * π ^ 2 * (t - τ) * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I) *
      fourier (Ndiff τ) ξ) z
  let V : L2R3 := schrodL2 t (∫ τ in t₁..t₂, schrodL2 (-τ) (NdiffL2 τ))
  suffices hmain : (fun z : R3 => ∫ τ in t₁..t₂, Ut τ z) =ᵐ[volume] (V : R3 → ℂ) by
    filter_upwards [hmain, Lp.coeFn_smul (-Complex.I) V] with z h1 h2
    rw [h2, Pi.smul_apply, smul_eq_mul, h1]
  have hNdiff_c : ContinuousOn (Function.uncurry Ndiff) (Icc a b ×ˢ univ) :=
    ((Complex.continuous_ofReal.comp_continuousOn (hu1_c.norm.pow 4)).mul hu1_c).sub
      ((Complex.continuous_ofReal.comp_continuousOn (hu0_c.norm.pow 4)).mul hu0_c)
  have hNdiff_s : ∀ τ ∈ Icc a b, ∃ g : SchwartzMap R3 ℂ, Ndiff τ = g := fun τ hτ => by
    obtain ⟨f1, hf1⟩ := hu1_s τ hτ; obtain ⟨f0, hf0⟩ := hu0_s τ hτ
    refine ⟨schwartzNL f1 - schwartzNL f0, ?_⟩
    ext y; simp only [Ndiff, hf1, hf0, SchwartzMap.sub_apply, schwartzNL_apply]
  have hUt_ae : ∀ τ ∈ Icc a b, Ut τ =ᵐ[volume] (schrodL2 (t - τ) (NdiffL2 τ) : R3 → ℂ) := fun τ hτ => by
    obtain ⟨g, hg⟩ := hNdiff_s τ hτ
    have hL2_eq : NdiffL2 τ = g.toLp 2 volume := by
      ext1; filter_upwards [hN_ae τ hτ, g.coeFn_toLp 2 volume] with y h1 h2; rw [h1, h2, ← hg]
    rw [hL2_eq]
    have hUt_eq : Ut τ = schrodSchwartz g (t - τ) := by
      ext z; dsimp only [Ut, schrodSchwartz, schrodMult]; rw [hg, Real.fourierInv_eq]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp only [Circle.smul_def, smul_eq_mul]; congr 2
    rw [hUt_eq]; exact (schrodSchwartz_ae_eq g (t - τ)).symm
  -- Step 1: Joint Measurable of (Icc a b ×ˢ univ).indicator (fun p => fourier (Ndiff p.1) p.2)
  let μp : Measure (ℝ × R3) := (volume.restrict (Icc a b)).prod volume
  let F_ind : ℝ × R3 → ℂ := (Icc a b ×ˢ (Set.univ : Set R3)).indicator (fun p => fourier (Ndiff p.1) p.2)
  have hF_meas : Measurable F_ind := by
    let Fn : ℕ → ℝ × R3 → ℂ := fun n p =>
      ∫ x in Metric.closedBall (0 : R3) (n : ℝ), (Real.fourierChar (-(inner ℝ x p.2) : ℝ) : ℂ) * Ndiff p.1 x
    have hFn_c : ∀ n : ℕ, ContinuousOn (Fn n) (Icc a b ×ˢ univ) := fun n => by
      intro ⟨τ₀, ξ₀⟩ hp₀
      let B : Set R3 := Metric.closedBall (0 : R3) (n : ℝ)
      let K : Set ((ℝ × R3) × R3) := (Icc a b ×ˢ Metric.closedBall ξ₀ 1) ×ˢ B
      have hK_c : IsCompact K := (isCompact_Icc.prod (isCompact_closedBall _ _)).prod (isCompact_closedBall _ _)
      have hker_c : ContinuousOn (fun q : (ℝ × R3) × R3 => (Real.fourierChar (-(inner ℝ q.2 q.1.2) : ℝ) : ℂ) * Ndiff q.1.1 q.2)
          ((Icc a b ×ˢ (Set.univ : Set R3)) ×ˢ (Set.univ : Set R3)) := by
        have hq1 : Continuous (fun q : (ℝ × R3) × R3 => q.1) := continuous_fst
        have hq11 : Continuous (fun q : (ℝ × R3) × R3 => q.1.1) := continuous_fst.comp hq1
        have hq12 : Continuous (fun q : (ℝ × R3) × R3 => q.1.2) := continuous_snd.comp hq1
        have hq2 : Continuous (fun q : (ℝ × R3) × R3 => q.2) := continuous_snd
        have hc1 : Continuous (fun q : (ℝ × R3) × R3 => (Real.fourierChar (-(inner ℝ q.2 q.1.2) : ℝ) : ℂ)) :=
          continuous_subtype_val.comp (Real.continuous_fourierChar.comp (hq2.inner hq12).neg)
        have hq_pair : Continuous (fun q : (ℝ × R3) × R3 => (q.1.1, q.2)) := by fun_prop
        have hu1' : ContinuousOn (fun q : (ℝ × R3) × R3 => u1 q.1.1 q.2)
            ((Icc a b ×ˢ (Set.univ : Set R3)) ×ˢ (Set.univ : Set R3)) :=
          hu1_c.comp hq_pair.continuousOn (fun q hq => ⟨hq.1.1, Set.mem_univ _⟩)
        have hu0' : ContinuousOn (fun q : (ℝ × R3) × R3 => u0 q.1.1 q.2)
            ((Icc a b ×ˢ (Set.univ : Set R3)) ×ˢ (Set.univ : Set R3)) :=
          hu0_c.comp hq_pair.continuousOn (fun q hq => ⟨hq.1.1, Set.mem_univ _⟩)
        have hc2 : ContinuousOn (fun q : (ℝ × R3) × R3 => Ndiff q.1.1 q.2)
            ((Icc a b ×ˢ (Set.univ : Set R3)) ×ˢ (Set.univ : Set R3)) :=
          ((Complex.continuous_ofReal.comp_continuousOn (hu1'.norm.pow 4)).mul hu1').sub
            ((Complex.continuous_ofReal.comp_continuousOn (hu0'.norm.pow 4)).mul hu0')
        exact hc1.continuousOn.mul hc2
      obtain ⟨M, hM⟩ := hK_c.exists_bound_of_continuousOn
        (hker_c.mono fun q hq => ⟨⟨hq.1.1, Set.mem_univ _⟩, Set.mem_univ _⟩)
      have hU_mem : (Icc a b ×ˢ Metric.closedBall ξ₀ 1) ∈ 𝓝[Icc a b ×ˢ univ] (τ₀, ξ₀) := by
        rw [nhdsWithin_prod_eq, nhdsWithin_univ]
        exact Filter.prod_mem_prod self_mem_nhdsWithin (Metric.closedBall_mem_nhds ξ₀ zero_lt_one)
      refine continuousWithinAt_of_dominated (bound := fun _ => max M 0)
        (Filter.eventually_of_mem hU_mem fun p hp =>
          ((hker_c.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun x _ => ⟨⟨hp.1, Set.mem_univ _⟩, Set.mem_univ _⟩)).mono (Set.subset_univ _)).aestronglyMeasurable measurableSet_closedBall)
        (Filter.eventually_of_mem hU_mem fun p hp => ae_restrict_of_forall_mem measurableSet_closedBall fun x hx =>
          (hM (p, x) ⟨hp, hx⟩).trans (le_max_left _ _))
        (integrableOn_const (hs := measure_closedBall_lt_top.ne))
        (ae_restrict_of_forall_mem measurableSet_closedBall fun x _ =>
          (hker_c.comp (continuous_id.prodMk continuous_const).continuousOn
            (fun p hp => ⟨hp, Set.mem_univ _⟩)).continuousWithinAt ⟨hp₀.1, Set.mem_univ _⟩)
    have hFn_m : ∀ n : ℕ, Measurable ((Icc a b ×ˢ (Set.univ : Set R3)).indicator (Fn n)) := fun n => by
      have hs_m : MeasurableSet (Icc a b ×ˢ (Set.univ : Set R3)) := measurableSet_Icc.prod MeasurableSet.univ
      intro s hs
      rw [Set.indicator_preimage]
      have h1 : MeasurableSet ((Icc a b ×ˢ (Set.univ : Set R3)) ∩ Fn n ⁻¹' s) := by
        have hcont : Continuous ((Icc a b ×ˢ (Set.univ : Set R3)).domRestrict (Fn n)) :=
          continuousOn_iff_continuous_domRestrict.mp (hFn_c n)
        have h2 : MeasurableSet (Subtype.val '' (((Icc a b ×ˢ (Set.univ : Set R3)).domRestrict (Fn n)) ⁻¹' s)) :=
          (MeasurableEmbedding.subtype_coe hs_m).measurableSet_image.mpr (hcont.measurable hs)
        have heq : (Icc a b ×ˢ (Set.univ : Set R3)) ∩ Fn n ⁻¹' s =
            Subtype.val '' (((Icc a b ×ˢ (Set.univ : Set R3)).domRestrict (Fn n)) ⁻¹' s) := by
          ext p; constructor
          · rintro ⟨hp, hps⟩; exact ⟨⟨p, hp⟩, hps, rfl⟩
          · rintro ⟨⟨p, hp⟩, hps, rfl⟩; exact ⟨hp, hps⟩
        rw [heq]; exact h2
      dsimp only [Set.ite]
      rw [Set.inter_comm] at h1
      exact h1.union ((show MeasurableSet ((0 : ℝ × R3 → ℂ) ⁻¹' s) from (measurable_const (a := (0 : ℂ))) hs).diff hs_m)
    refine measurable_of_tendsto_metrizable hFn_m (tendsto_pi_nhds.mpr fun ⟨τ, ξ⟩ => ?_)
    by_cases hτ : τ ∈ Icc a b
    · have hmem : (τ, ξ) ∈ Icc a b ×ˢ (Set.univ : Set R3) := ⟨hτ, Set.mem_univ _⟩
      simp_rw [Set.indicator_of_mem hmem]
      dsimp only [F_ind]; rw [Set.indicator_of_mem hmem]
      obtain ⟨g, hg⟩ := hNdiff_s τ hτ
      have hint : Integrable (fun x : R3 => ‖Ndiff τ x‖) volume := by rw [hg]; exact g.integrable.norm
      rw [Real.fourier_eq]
      have hFn_eq : ∀ n : ℕ, Fn n (τ, ξ) = ∫ x : R3, (Metric.closedBall (0 : R3) (n : ℝ)).indicator
          (fun x => (Real.fourierChar (-(inner ℝ x ξ) : ℝ) : ℂ) * Ndiff τ x) x := fun n =>
        (integral_indicator measurableSet_closedBall).symm
      simp_rw [hFn_eq]
      have hNdiff_c_τ : Continuous (Ndiff τ) := by rw [hg]; exact g.continuous
      have hlim := tendsto_integral_of_dominated_convergence
        (F := fun n x => (Metric.closedBall (0 : R3) (n : ℝ)).indicator
          (fun x => (Real.fourierChar (-(inner ℝ x ξ) : ℝ) : ℂ) * Ndiff τ x) x)
        (fun x => ‖Ndiff τ x‖)
        (fun n => (((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          (continuous_id.inner continuous_const).neg)).mul hNdiff_c_τ).aestronglyMeasurable).indicator measurableSet_closedBall)
        hint
        (fun n => Eventually.of_forall fun x => by
          by_cases hx : x ∈ Metric.closedBall (0 : R3) (n : ℝ)
          · rw [Set.indicator_of_mem hx, norm_mul, Circle.norm_coe, one_mul]
          · rw [Set.indicator_of_notMem hx, norm_zero]; exact norm_nonneg _)
        (Eventually.of_forall fun x => by
          obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
          have hx : x ∈ Metric.closedBall (0 : R3) (n : ℝ) := by
            rw [Metric.mem_closedBall, dist_zero_right]
            exact hN.trans (by exact_mod_cast hn)
          exact (Set.indicator_of_mem hx _).symm)
      have heq : (∫ x : R3, (Real.fourierChar (-(inner ℝ x ξ) : ℝ) : ℂ) * Ndiff τ x) =
          ∫ x : R3, Real.fourierChar (-(inner ℝ x ξ) : ℝ) • Ndiff τ x :=
        integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [Circle.smul_def, smul_eq_mul])
      rwa [heq] at hlim
    · have hnm : (τ, ξ) ∉ Icc a b ×ˢ (Set.univ : Set R3) := fun h => hτ h.1
      simp_rw [Set.indicator_of_notMem hnm]
      dsimp only [F_ind]; rw [Set.indicator_of_notMem hnm]
      exact tendsto_const_nhds
  -- Step 2: Joint AEStronglyMeasurable of (τ, z) ↦ Ut τ z on μp
  have hUt_asm : AEStronglyMeasurable (Function.uncurry Ut) μp := by
    let Um : ℕ → ℝ × R3 → ℂ := fun m p =>
      ∫ ξ in Metric.closedBall (0 : R3) (m : ℝ),
        (Real.fourierChar (inner ℝ ξ p.2 : ℝ) : ℂ) *
          Complex.exp (((-(4 * π ^ 2 * (t - p.1) * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I) * F_ind (p.1, ξ)
    have hUm_sm : ∀ m : ℕ, StronglyMeasurable (Um m) := fun m => by
      let νm : Measure R3 := volume.restrict (Metric.closedBall (0 : R3) (m : ℝ))
      have hq1 : Continuous (fun q : (ℝ × R3) × R3 => q.1) := continuous_fst
      have hq11 : Continuous (fun q : (ℝ × R3) × R3 => q.1.1) := continuous_fst.comp hq1
      have hq12 : Continuous (fun q : (ℝ × R3) × R3 => q.1.2) := continuous_snd.comp hq1
      have hq2 : Continuous (fun q : (ℝ × R3) × R3 => q.2) := continuous_snd
      have hc1 : Continuous (fun q : (ℝ × R3) × R3 => (Real.fourierChar (inner ℝ q.2 q.1.2 : ℝ) : ℂ) *
          Complex.exp (((-(4 * π ^ 2 * (t - q.1.1) * ‖q.2‖ ^ 2) : ℝ) : ℂ) * Complex.I)) :=
        (continuous_subtype_val.comp (Real.continuous_fourierChar.comp (hq2.inner hq12))).mul
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            (((continuous_const.mul (continuous_const.sub hq11)).mul (hq2.norm.pow 2)).neg)).mul continuous_const))
      have hm_all : Measurable (fun q : (ℝ × R3) × R3 =>
          (Real.fourierChar (inner ℝ q.2 q.1.2 : ℝ) : ℂ) *
            Complex.exp (((-(4 * π ^ 2 * (t - q.1.1) * ‖q.2‖ ^ 2) : ℝ) : ℂ) * Complex.I) * F_ind (q.1.1, q.2)) :=
        hc1.measurable.mul (hF_meas.comp (hq11.measurable.prodMk hq2.measurable))
      exact hm_all.stronglyMeasurable.integral_prod_right' (ν := νm)
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun m => (hUm_sm m).aestronglyMeasurable) ?_
    have hae : ∀ᵐ p : ℝ × R3 ∂μp, p.1 ∈ Icc a b :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    refine hae.mono fun ⟨τ, z⟩ hτ => ?_
    obtain ⟨g, hg⟩ := hNdiff_s τ hτ
    have hFg_int : Integrable (fun ξ : R3 => ‖fourier (Ndiff τ) ξ‖) volume := by
      rw [hg]; exact ((SchwartzMap.fourierTransformCLM ℂ g).integrable).norm
    dsimp only [Function.uncurry, Ut]
    rw [Real.fourierInv_eq]
    have hUm_eq : ∀ m : ℕ, Um m (τ, z) = ∫ ξ : R3, (Metric.closedBall (0 : R3) (m : ℝ)).indicator
        (fun ξ => (Real.fourierChar (inner ℝ ξ z : ℝ) : ℂ) *
          Complex.exp (((-(4 * π ^ 2 * (t - τ) * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I) * fourier (Ndiff τ) ξ) ξ := fun m => by
      dsimp only [Um]; rw [← integral_indicator measurableSet_closedBall]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      by_cases hξ : ξ ∈ Metric.closedBall (0 : R3) (m : ℝ)
      · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ]
        dsimp only [F_ind]
        rw [Set.indicator_of_mem (show (τ, ξ) ∈ Icc a b ×ˢ (Set.univ : Set R3) from ⟨hτ, Set.mem_univ ξ⟩)]
      · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ]
    simp_rw [hUm_eq]
    have hFg_c : Continuous (fourier (Ndiff τ)) := by rw [hg]; exact (SchwartzMap.fourierTransformCLM ℂ g).continuous
    have hlim := tendsto_integral_of_dominated_convergence
      (F := fun m ξ => (Metric.closedBall (0 : R3) (m : ℝ)).indicator
        (fun ξ => (Real.fourierChar (inner ℝ ξ z : ℝ) : ℂ) *
          Complex.exp (((-(4 * π ^ 2 * (t - τ) * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I) * fourier (Ndiff τ) ξ) ξ)
      (fun ξ => ‖fourier (Ndiff τ) ξ‖)
      (fun m => (((continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const))).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          ((continuous_const.mul (continuous_norm.pow 2)).neg)).mul continuous_const))).mul
        hFg_c).aestronglyMeasurable.indicator measurableSet_closedBall)
      hFg_int
      (fun m => Eventually.of_forall fun ξ => by
        by_cases hξ : ξ ∈ Metric.closedBall (0 : R3) (m : ℝ)
        · rw [Set.indicator_of_mem hξ, norm_mul, norm_mul, Circle.norm_coe, Complex.norm_exp_ofReal_mul_I, one_mul, one_mul]
        · rw [Set.indicator_of_notMem hξ, norm_zero]; exact norm_nonneg _)
      (Eventually.of_forall fun ξ => by
        obtain ⟨N, hN⟩ := exists_nat_ge ‖ξ‖
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun m hm => ?_⟩)
        have hξ : ξ ∈ Metric.closedBall (0 : R3) (m : ℝ) := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact hN.trans (by exact_mod_cast hm)
        exact (Set.indicator_of_mem hξ _).symm)
    have heq : (∫ ξ : R3, (Real.fourierChar (inner ℝ ξ z : ℝ) : ℂ) *
          Complex.exp (((-(4 * π ^ 2 * (t - τ) * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I) * fourier (Ndiff τ) ξ) =
        ∫ ξ : R3, Real.fourierChar (inner ℝ ξ z : ℝ) •
          (Complex.exp (((-(4 * π ^ 2 * (t - τ) * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I) * fourier (Ndiff τ) ξ) :=
      integral_congr_ae (Eventually.of_forall fun ξ => by dsimp only; rw [Circle.smul_def, smul_eq_mul, mul_assoc])
    rwa [heq] at hlim
  -- Step 3: For every ball B = closedBall 0 R, Ut is jointly integrable on (uIoc t₁ t₂) × B,
  -- and testing against L^2 functions supported on B identifies ∫ τ in t₁..t₂, Ut τ z = V z a.e. on B!
  have hsub_u : uIoc t₁ t₂ ⊆ Icc a b := Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ht₁ ht₂)
  have hball_ae : ∀ R : ℕ, ∀ᵐ z ∂(volume.restrict (Metric.closedBall (0 : R3) (R : ℝ))),
      (∫ τ in t₁..t₂, Ut τ z) = (V : R3 → ℂ) z := by
    intro R
    set B : Set R3 := Metric.closedBall (0 : R3) (R : ℝ)
    let μB : Measure (ℝ × R3) := (volume.restrict (uIoc t₁ t₂)).prod (volume.restrict B)
    have hUt_intB : Integrable (Function.uncurry Ut) μB := by
      have hle_m : μB ≤ μp := Measure.prod_mono (Measure.restrict_mono hsub_u le_rfl) Measure.restrict_le_self
      refine ⟨hUt_asm.mono_measure hle_m, ?_⟩
      rw [← hasFiniteIntegral_norm_iff, hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => norm_nonneg _),
        lintegral_prod _ (hUt_asm.mono_measure hle_m).norm.aemeasurable.ennreal_ofReal]
      have hnorm2_L2 : ∀ w : L2R3, (∫⁻ z : R3, (ENNReal.ofReal ‖(w : R3 → ℂ) z‖) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = ENNReal.ofReal ‖w‖ := fun w => by
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top w),
          eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
        simp only [ENNReal.toReal_ofNat]
        congr 1; exact lintegral_congr fun z => by rw [ofReal_norm]
      have hcs_τ : ∀ τ ∈ uIoc t₁ t₂, ∫⁻ z in B, ENNReal.ofReal ‖Ut τ z‖ ≤
          (volume B) ^ (1 / 2 : ℝ) * ENNReal.ofReal ‖NdiffL2 τ‖ := fun τ hτ => by
        have hτ_icc : τ ∈ Icc a b := hsub_u hτ
        set w : L2R3 := schrodL2 (t - τ) (NdiffL2 τ)
        have h1 : ∫⁻ z in B, ENNReal.ofReal ‖Ut τ z‖ =
            ∫⁻ z in B, ENNReal.ofReal ‖(w : R3 → ℂ) z‖ :=
          lintegral_congr_ae (ae_restrict_of_ae ((hUt_ae τ hτ_icc).mono fun z hz => by dsimp only; rw [hz]))
        rw [h1]
        have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict B) Real.HolderConjugate.two_two
          (f := fun _ => (1 : ℝ≥0∞)) (g := fun z => ENNReal.ofReal ‖(w : R3 → ℂ) z‖)
          aemeasurable_const ((Lp.memLp w).aestronglyMeasurable.norm.aemeasurable.ennreal_ofReal.mono_measure Measure.restrict_le_self)
        have h1B : (∫⁻ _ in B, (1 : ℝ≥0∞) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = (volume B) ^ (1 / 2 : ℝ) := by
          simp only [ENNReal.one_rpow, setLIntegral_const, one_mul]
        have h1m : (∫⁻ z in B, ((fun _ : R3 => (1 : ℝ≥0∞)) * fun z => ENNReal.ofReal ‖(w : R3 → ℂ) z‖) z) =
            ∫⁻ z in B, ENNReal.ofReal ‖(w : R3 → ℂ) z‖ := lintegral_congr fun _ => by simp only [Pi.mul_apply, one_mul]
        rw [h1m, h1B] at hh
        refine hh.trans (mul_le_mul' le_rfl ?_)
        have h2 : (∫⁻ z in B, (ENNReal.ofReal ‖(w : R3 → ℂ) z‖) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
            (∫⁻ z : R3, (ENNReal.ofReal ‖(w : R3 → ℂ) z‖) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by norm_num)
        refine h2.trans (le_of_eq ?_)
        rw [hnorm2_L2 w, (schrodL2 (t - τ)).norm_map (NdiffL2 τ)]
      have htot : ∫⁻ τ in uIoc t₁ t₂, ∫⁻ z in B, ENNReal.ofReal ‖Ut τ z‖ ≤
          (volume B) ^ (1 / 2 : ℝ) * ∫⁻ τ in uIoc t₁ t₂, ENNReal.ofReal ‖NdiffL2 τ‖ := by
        refine (setLIntegral_mono_ae' measurableSet_uIoc (Eventually.of_forall hcs_τ)).trans (le_of_eq ?_)
        exact lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg (by norm_num) measure_closedBall_lt_top.ne).ne
      refine lt_of_le_of_lt htot (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) measure_closedBall_lt_top.ne) ?_)
      rw [← ofReal_integral_eq_lintegral_ofReal (hN_int.mono_set hsub_u).norm (Eventually.of_forall fun _ => norm_nonneg _)]
      exact ENNReal.ofReal_lt_top
    -- Hence z ↦ ∫ τ in t₁..t₂, Ut τ z is IntegrableOn B, and agrees with V on all bounded L^2 test functions φ on B!
    have hI_intB : IntegrableOn (fun z : R3 => ∫ τ in t₁..t₂, Ut τ z) B volume := by
      have h1 : Integrable (fun z : R3 => ∫ τ in uIoc t₁ t₂, Ut τ z) (volume.restrict B) :=
        hUt_intB.integral_prod_right
      rcases le_total t₁ t₂ with hle | hge
      · rw [Set.uIoc_of_le hle] at h1
        exact h1.congr (Eventually.of_forall fun z => (intervalIntegral.integral_of_le hle).symm)
      · rw [Set.uIoc_of_ge hge] at h1
        exact h1.neg.congr (Eventually.of_forall fun z => (intervalIntegral.integral_of_ge hge).symm)
    have hV_intB : IntegrableOn (V : R3 → ℂ) B volume := by
      haveI : IsFiniteMeasure (volume.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
      exact ((Lp.memLp V).restrict B).integrable (by norm_num)
    let diff : R3 → ℂ := fun z => (∫ τ in t₁..t₂, Ut τ z) - (V : R3 → ℂ) z
    have hdiff_int : IntegrableOn diff B volume := hI_intB.sub hV_intB
    let diffm : R3 → ℂ := hdiff_int.aestronglyMeasurable.mk diff
    have hdiffm_m : Measurable diffm := hdiff_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hdiffm_ae : diff =ᵐ[volume.restrict B] diffm := hdiff_int.aestronglyMeasurable.ae_eq_mk
    let sgn : R3 → ℂ := fun z => if diffm z = 0 then 0 else diffm z / (‖diffm z‖ : ℂ)
    let φf : R3 → ℂ := B.indicator sgn
    have hφ_mem : MemLp φf 2 volume := by
      have hsgn_m : Measurable sgn :=
        measurable_const.ite (measurableSet_eq_fun hdiffm_m measurable_const)
          (hdiffm_m.div (Complex.continuous_ofReal.measurable.comp hdiffm_m.norm))
      refine (memLp_indicator_const (μ := volume) 2 (measurableSet_closedBall (x := (0 : R3)) (ε := (R : ℝ))) (1 : ℝ)
          (Or.inr measure_closedBall_lt_top.ne)).mono
        (hsgn_m.indicator measurableSet_closedBall).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
      dsimp only [φf]; by_cases hz : z ∈ B
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, norm_one]; dsimp only [sgn]; split_ifs with h0
        · simp
        · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h0)]
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, norm_zero, norm_zero]
    let φ : L2R3 := hφ_mem.toLp φf
    have hφ_ae : (φ : R3 → ℂ) =ᵐ[volume] φf := hφ_mem.coeFn_toLp
    have hpair_eq : ∫ z in B, starRingEnd ℂ (sgn z) * (∫ τ in t₁..t₂, Ut τ z) =
        ∫ z in B, starRingEnd ℂ (sgn z) * (V : R3 → ℂ) z := by
      -- RHS = inner ℂ φ V = ∫ τ in t₁..t₂, inner ℂ φ (schrodL2 (t - τ) (NdiffL2 τ))
      have hrhs : ∫ z in B, starRingEnd ℂ (sgn z) * (V : R3 → ℂ) z = inner ℂ φ V := by
        rw [L2.inner_def, ← integral_indicator measurableSet_closedBall]
        refine integral_congr_ae (hφ_ae.mono fun z hz => ?_)
        dsimp only; rw [hz, RCLike.inner_apply, mul_comm]; dsimp only [φf]
        by_cases hzB : z ∈ B
        · rw [Set.indicator_of_mem hzB, Set.indicator_of_mem hzB]
        · rw [Set.indicator_of_notMem hzB, Set.indicator_of_notMem hzB, map_zero, zero_mul]
      have hinner_V : inner ℂ φ V = ∫ τ in t₁..t₂, inner ℂ φ (schrodL2 (t - τ) (NdiffL2 τ)) := by
        have hint_t : IntervalIntegrable (fun τ => schrodL2 (-τ) (NdiffL2 τ)) volume t₁ t₂ :=
          (integrableOn_schrodL2_neg (hN_int.mono_set (Set.uIcc_subset_Icc ht₁ ht₂))).intervalIntegrable
        dsimp only [V]
        rw [show inner ℂ φ (schrodL2 t (∫ τ in t₁..t₂, schrodL2 (-τ) (NdiffL2 τ))) =
            inner ℂ (schrodL2 (-t) φ) (∫ τ in t₁..t₂, schrodL2 (-τ) (NdiffL2 τ)) by rw [inner_schrodL2, neg_neg],
          show inner ℂ (schrodL2 (-t) φ) (∫ τ in t₁..t₂, schrodL2 (-τ) (NdiffL2 τ)) =
            (innerSL ℂ (schrodL2 (-t) φ)) _ from rfl,
          ← (innerSL ℂ (schrodL2 (-t) φ)).intervalIntegral_comp_comm hint_t]
        refine intervalIntegral.integral_congr fun τ _ => ?_
        change inner ℂ (schrodL2 (-t) φ) (schrodL2 (-τ) (NdiffL2 τ)) = _
        rw [inner_schrodL2, neg_neg, schrodL2_comp, ← sub_eq_add_neg]
      -- LHS: swap ∫ z in B and ∫ τ in t₁..t₂ using hUt_intB and ‖sgn z‖ ≤ 1!
      have hsgn_m : Measurable sgn :=
        measurable_const.ite (measurableSet_eq_fun hdiffm_m measurable_const)
          (hdiffm_m.div (Complex.continuous_ofReal.measurable.comp hdiffm_m.norm))
      have hprod_int : Integrable (fun p : ℝ × R3 => starRingEnd ℂ (sgn p.2) * Ut p.1 p.2) μB := by
        refine hUt_intB.norm.mono' ((Complex.continuous_conj.measurable.comp (hsgn_m.comp measurable_snd)).aestronglyMeasurable.mul
          hUt_intB.aestronglyMeasurable) (Eventually.of_forall fun p => ?_)
        rw [norm_mul, Complex.norm_conj]
        have hs1 : ‖sgn p.2‖ ≤ 1 := by
          dsimp only [sgn]; split_ifs with h0
          · simp
          · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h0)]
        exact mul_le_of_le_one_left (norm_nonneg _) hs1
      have hswap : ∫ z in B, starRingEnd ℂ (sgn z) * (∫ τ in t₁..t₂, Ut τ z) =
          ∫ τ in t₁..t₂, ∫ z in B, starRingEnd ℂ (sgn z) * Ut τ z := by
        have hpull : ∀ z : R3, starRingEnd ℂ (sgn z) * (∫ τ in t₁..t₂, Ut τ z) =
            ∫ τ in t₁..t₂, starRingEnd ℂ (sgn z) * Ut τ z := fun z => (intervalIntegral.integral_const_mul _ _).symm
        simp_rw [hpull]
        rcases le_total t₁ t₂ with hle | hge
        · simp_rw [intervalIntegral.integral_of_le hle]
          dsimp only [μB] at hprod_int; rw [Set.uIoc_of_le hle] at hprod_int
          exact (integral_integral_swap hprod_int).symm
        · simp_rw [intervalIntegral.integral_of_ge hge]
          dsimp only [μB] at hprod_int; rw [Set.uIoc_of_ge hge] at hprod_int
          rw [integral_neg, ← integral_integral_swap hprod_int]
      rw [hrhs, hinner_V, hswap]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ => ?_)
      have hτ_icc : τ ∈ Icc a b := hsub_u hτ
      rw [L2.inner_def, ← integral_indicator measurableSet_closedBall]
      refine integral_congr_ae ?_
      filter_upwards [hφ_ae, hUt_ae τ hτ_icc] with z h1 h2
      by_cases hzB : z ∈ B
      · rw [Set.indicator_of_mem hzB, h1, h2, RCLike.inner_apply, mul_comm]; dsimp only [φf]; rw [Set.indicator_of_mem hzB]
      · rw [Set.indicator_of_notMem hzB, h1, RCLike.inner_apply, mul_comm]; dsimp only [φf]; rw [Set.indicator_of_notMem hzB, map_zero, zero_mul]
    have hint_diff0 : ∫ z in B, ‖diffm z‖ = 0 := by
      have h0 : ∫ z in B, starRingEnd ℂ (sgn z) * diff z = 0 := by
        have hsub : (fun z => starRingEnd ℂ (sgn z) * diff z) =
            fun z => starRingEnd ℂ (sgn z) * (∫ τ in t₁..t₂, Ut τ z) - starRingEnd ℂ (sgn z) * (V : R3 → ℂ) z := by
          ext z; dsimp only [diff]; ring
        have hs1 : ∀ z, ‖sgn z‖ ≤ 1 := fun z => by
          dsimp only [sgn]; split_ifs with h0
          · simp
          · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h0)]
        have hsgn_m : Measurable sgn :=
          measurable_const.ite (measurableSet_eq_fun hdiffm_m measurable_const)
            (hdiffm_m.div (Complex.continuous_ofReal.measurable.comp hdiffm_m.norm))
        have hi1 : IntegrableOn (fun z => starRingEnd ℂ (sgn z) * (∫ τ in t₁..t₂, Ut τ z)) B volume :=
          hI_intB.norm.mono' ((Complex.continuous_conj.measurable.comp hsgn_m).aestronglyMeasurable.mul hI_intB.aestronglyMeasurable)
            (Eventually.of_forall fun z => by rw [norm_mul, Complex.norm_conj]; exact mul_le_of_le_one_left (norm_nonneg _) (hs1 z))
        have hi2 : IntegrableOn (fun z => starRingEnd ℂ (sgn z) * (V : R3 → ℂ) z) B volume :=
          hV_intB.norm.mono' ((Complex.continuous_conj.measurable.comp hsgn_m).aestronglyMeasurable.mul hV_intB.aestronglyMeasurable)
            (Eventually.of_forall fun z => by rw [norm_mul, Complex.norm_conj]; exact mul_le_of_le_one_left (norm_nonneg _) (hs1 z))
        rw [hsub, integral_sub hi1 hi2, hpair_eq, sub_self]
      have hpt : (fun z => starRingEnd ℂ (sgn z) * diff z) =ᵐ[volume.restrict B] fun z => ((‖diffm z‖ : ℝ) : ℂ) := by
        refine hdiffm_ae.mono fun z hz => ?_
        dsimp only; rw [hz]; dsimp only [sgn]; split_ifs with h0
        · simp [h0]
        · rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul']
          push_cast; field_simp [show (‖diffm z‖ : ℂ) ≠ 0 by exact_mod_cast norm_ne_zero_iff.mpr h0]
      rw [integral_congr_ae hpt,
        show (fun z => ((‖diffm z‖ : ℝ) : ℂ)) = fun z => Complex.ofRealCLM ‖diffm z‖ from rfl,
        Complex.ofRealCLM.integral_comp_comm (hdiff_int.congr hdiffm_ae).norm] at h0
      exact Complex.ofReal_eq_zero.mp h0
    have hae0 : (fun z => ‖diffm z‖) =ᵐ[volume.restrict B] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) (hdiff_int.congr hdiffm_ae).norm).mp hint_diff0
    filter_upwards [hdiffm_ae, hae0] with z h1 h2
    have h3 : diff z = 0 := by rw [h1]; exact norm_eq_zero.mp h2
    exact sub_eq_zero.mp h3
  -- Patch countably many balls closedBall 0 R → a.e. on all of ℝ^3!
  have hunion : (Set.univ : Set R3) = ⋃ R : ℕ, Metric.closedBall (0 : R3) (R : ℝ) := by
    ext z; simp only [Set.mem_univ, Set.mem_iUnion, Metric.mem_closedBall, dist_zero_right, true_iff]
    exact exists_nat_ge ‖z‖
  have hnull : volume {z : R3 | (∫ τ in t₁..t₂, Ut τ z) ≠ (V : R3 → ℂ) z} = 0 := by
    have hsub : {z : R3 | (∫ τ in t₁..t₂, Ut τ z) ≠ (V : R3 → ℂ) z} ⊆
        ⋃ R : ℕ, (Metric.closedBall (0 : R3) (R : ℝ) ∩ {z : R3 | (∫ τ in t₁..t₂, Ut τ z) ≠ (V : R3 → ℂ) z}) := by
      intro z hz
      obtain ⟨R, hR⟩ := exists_nat_ge ‖z‖
      exact Set.mem_iUnion.mpr ⟨R, by rw [Metric.mem_closedBall, dist_zero_right]; exact hR, hz⟩
    refine measure_mono_null hsub (measure_iUnion_null fun R => ?_)
    have h1 := hball_ae R
    rw [ae_restrict_iff' measurableSet_closedBall, ae_iff] at h1
    convert h1 using 2
    ext z; simp [and_comm]
  exact ae_iff.mpr hnull

end ShortTimePart6


section B8Helpers
open MeasureTheory Set Filter Real FourierTransform NLSCritical Complex Function EuclideanSpace
open scoped ENNReal ContDiff InnerProductSpace Laplacian Topology

lemma b8s_tri3 (f g₁ g₂ g₃ : R3 → ℂ) (v v₁ v₂ v₃ : L2R3)
    (hv : v = v₁ + v₂ + v₃)
    (hf : (v : R3 → ℂ) =ᵐ[volume] f) (hg1 : (v₁ : R3 → ℂ) =ᵐ[volume] g₁)
    (hg2 : (v₂ : R3 → ℂ) =ᵐ[volume] g₂) (hg3 : (v₃ : R3 → ℂ) =ᵐ[volume] g₃) :
    (∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) * (∫⁻ y : R3, ENNReal.ofReal (‖f (y + h) - f y‖ ^ 4)) ^ (2 : ℝ)) ≤
      ENNReal.ofReal (3 ^ 8) *
        ((∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) * (∫⁻ y : R3, ENNReal.ofReal (‖g₁ (y + h) - g₁ y‖ ^ 4)) ^ (2 : ℝ)) +
         (∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) * (∫⁻ y : R3, ENNReal.ofReal (‖g₂ (y + h) - g₂ y‖ ^ 4)) ^ (2 : ℝ)) +
         (∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) * (∫⁻ y : R3, ENNReal.ofReal (‖g₃ (y + h) - g₃ y‖ ^ 4)) ^ (2 : ℝ))) := by
  have hL2_B8 : ∀ (q : R3 → ℂ) (w : L2R3), (w : R3 → ℂ) =ᵐ[volume] q →
      ∀ h : R3, (∫⁻ y : R3, ENNReal.ofReal (‖q (y + h) - q y‖ ^ 4)) ^ (2 : ℝ) =
        (L2LrNorm 4 (translateL2 h w - w)) ^ (8 : ℝ) := fun q w hw h => by
    have htr : (translateL2 h w - w : L2R3) =ᵐ[volume] fun y => q (y + h) - q y := by
      filter_upwards [Lp.coeFn_sub (translateL2 h w) w, translateL2_ae_eq_of_ae_eq h hw, hw] with y h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    rw [L2LrNorm_eq_of_ae_eq htr, ← ENNReal.rpow_mul, show (1 / 4 : ℝ) * 8 = 2 by norm_num]
    congr 1; exact lintegral_congr fun y => by rw [Real.rpow_ofNat]
  have hhm : ∀ w : L2R3, Measurable (fun h : R3 => ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) * (L2LrNorm 4 (translateL2 h w - w)) ^ (8 : ℝ)) := fun w =>
    (continuous_norm.measurable.pow_const _).ennreal_ofReal.mul
      ((measurable_L2LrNorm_comp (by norm_num : (0 : ℝ) < 4)
        ((continuous_translateL2_apply w).sub continuous_const).stronglyMeasurable).pow_const _)
  simp_rw [hL2_B8 f v hf, hL2_B8 g₁ v₁ hg1, hL2_B8 g₂ v₂ hg2, hL2_B8 g₃ v₃ hg3]
  have hpt : ∀ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) * (L2LrNorm 4 (translateL2 h v - v)) ^ (8 : ℝ) ≤
      ENNReal.ofReal (3 ^ 8) *
        (ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) * (L2LrNorm 4 (translateL2 h v₁ - v₁)) ^ (8 : ℝ) +
         ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) * (L2LrNorm 4 (translateL2 h v₂ - v₂)) ^ (8 : ℝ) +
         ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) * (L2LrNorm 4 (translateL2 h v₃ - v₃)) ^ (8 : ℝ)) := fun h => by
    have hsub_eq : translateL2 h v - v =
        (translateL2 h v₁ - v₁) + (translateL2 h v₂ - v₂) + (translateL2 h v₃ - v₃) := by
      rw [hv, map_add, map_add]; abel
    have htri : L2LrNorm 4 (translateL2 h v - v) ≤
        L2LrNorm 4 (translateL2 h v₁ - v₁) + L2LrNorm 4 (translateL2 h v₂ - v₂) + L2LrNorm 4 (translateL2 h v₃ - v₃) := by
      rw [hsub_eq]
      exact (L2LrNorm_add_le (by norm_num) _ _).trans (add_le_add (L2LrNorm_add_le (by norm_num) _ _) le_rfl)
    set a1 := L2LrNorm 4 (translateL2 h v₁ - v₁)
    set a2 := L2LrNorm 4 (translateL2 h v₂ - v₂)
    set a3 := L2LrNorm 4 (translateL2 h v₃ - v₃)
    have hpow8 : (a1 + a2 + a3) ^ (8 : ℝ) ≤ ENNReal.ofReal (3 ^ 8) * (a1 ^ (8 : ℝ) + a2 ^ (8 : ℝ) + a3 ^ (8 : ℝ)) := by
      set M := max (max a1 a2) a3
      have hle : a1 + a2 + a3 ≤ ENNReal.ofReal 3 * M := by
        have h1 : a1 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
        have h2 : a2 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
        have h3 : a3 ≤ M := le_max_right _ _
        have h3M : ENNReal.ofReal 3 * M = M + M + M := by
          rw [ENNReal.ofReal_ofNat, show (3 : ℝ≥0∞) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]
        rw [h3M]; exact add_le_add (add_le_add h1 h2) h3
      have hM_le : M ^ (8 : ℝ) ≤ a1 ^ (8 : ℝ) + a2 ^ (8 : ℝ) + a3 ^ (8 : ℝ) := by
        dsimp only [M]
        rcases max_choice (max a1 a2) a3 with hm | hm
        · rw [hm]; rcases max_choice a1 a2 with hm' | hm'
          · rw [hm']; exact le_self_add.trans le_self_add
          · rw [hm']; exact le_add_self.trans le_self_add
        · rw [hm]; exact le_add_self
      calc (a1 + a2 + a3) ^ (8 : ℝ) ≤ (ENNReal.ofReal 3 * M) ^ (8 : ℝ) := ENNReal.rpow_le_rpow hle (by norm_num)
        _ = ENNReal.ofReal (3 ^ 8) * M ^ (8 : ℝ) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
              ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num), Real.rpow_ofNat]
        _ ≤ ENNReal.ofReal (3 ^ 8) * (a1 ^ (8 : ℝ) + a2 ^ (8 : ℝ) + a3 ^ (8 : ℝ)) := mul_le_mul' le_rfl hM_le
    refine (mul_le_mul' le_rfl ((ENNReal.rpow_le_rpow htri (by norm_num)).trans hpow8)).trans (le_of_eq ?_)
    rw [mul_left_comm]; congr 1; rw [mul_add, mul_add]
  refine (lintegral_mono hpt).trans (le_of_eq ?_)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  rw [lintegral_add_left (f := fun h => ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) * (L2LrNorm 4 (translateL2 h v₁ - v₁)) ^ (8 : ℝ) +
      ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) * (L2LrNorm 4 (translateL2 h v₂ - v₂)) ^ (8 : ℝ)) ((hhm v₁).add (hhm v₂)),
    lintegral_add_left (hhm v₁)]

set_option maxHeartbeats 800000 in
lemma b8s_am_L2 {c d : ℝ} {g : ℝ → R3 → ℂ} {v : ℝ → L2R3}
    (hv_sm : AEStronglyMeasurable v (volume.restrict (Icc c d)))
    (hv_ae : ∀ t ∈ Icc c d, (v t : R3 → ℂ) =ᵐ[volume] g t) :
    AEMeasurable (fun t : ℝ => ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
      (∫⁻ y : R3, ENNReal.ofReal (‖g t (y + h) - g t y‖ ^ 4)) ^ (2 : ℝ)) (volume.restrict (Icc c d)) := by
  let vm := hv_sm.mk v
  have hvm_sm : StronglyMeasurable vm := hv_sm.stronglyMeasurable_mk
  have htr_m : Measurable (fun p : ℝ × R3 => L2LrNorm 4 (translateL2 p.2 (vm p.1) - vm p.1)) := by
    have hpair_sm : StronglyMeasurable (fun p : ℝ × R3 => translateL2 p.2 (vm p.1) - vm p.1) := by
      have hcomp : StronglyMeasurable (fun p : ℝ × R3 => translateL2 p.2 (vm p.1)) := by
        have hcnt : Continuous (fun q : R3 × L2R3 => translateL2 q.1 q.2) := by
          rw [continuous_iff_continuousAt]; intro ⟨h₀, w₀⟩
          rw [Metric.continuousAt_iff]; intro ε hε
          obtain ⟨δ, hδ, hδ_le⟩ := Metric.continuous_iff.mp (continuous_translateL2_apply w₀) h₀ (ε / 2) (by linarith)
          refine ⟨min δ (ε / 2), lt_min hδ (by linarith), fun ⟨h', w'⟩ hdist => ?_⟩
          have hd1 : dist h' h₀ < δ := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hdist (min_le_left _ _))
          have hd2 : dist w' w₀ < ε / 2 := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hdist (min_le_right _ _))
          have htri : dist (translateL2 h' w') (translateL2 h₀ w₀) ≤
              dist (translateL2 h' w') (translateL2 h' w₀) + dist (translateL2 h' w₀) (translateL2 h₀ w₀) := dist_triangle _ _ _
          have hiso : dist (translateL2 h' w') (translateL2 h' w₀) = dist w' w₀ := by
            rw [dist_eq_norm, dist_eq_norm, ← map_sub, (translateL2 h').norm_map]
          have h1 := hδ_le h' hd1
          linarith
        exact hcnt.comp_stronglyMeasurable
          (StronglyMeasurable.prodMk (f := fun p : ℝ × R3 => p.2) (g := fun p : ℝ × R3 => vm p.1)
            continuous_snd.stronglyMeasurable (hvm_sm.comp_measurable measurable_fst))
      exact hcomp.sub (hvm_sm.comp_measurable measurable_fst)
    exact measurable_L2LrNorm_comp (by norm_num : (0 : ℝ) < 4) hpair_sm
  have hprod_m : Measurable (fun p : ℝ × R3 => ENNReal.ofReal (‖p.2‖ ^ (-(7 : ℝ))) *
      (L2LrNorm 4 (translateL2 p.2 (vm p.1) - vm p.1)) ^ (8 : ℝ)) :=
    ((continuous_norm.comp continuous_snd).measurable.pow_const _).ennreal_ofReal.mul (htr_m.pow_const _)
  refine (hprod_m.lintegral_prod_right' (ν := volume)).aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, hv_sm.ae_eq_mk] with t ht hvm_eq
  dsimp only [vm]; rw [← hvm_eq]
  refine lintegral_congr fun h => ?_
  have htr : (translateL2 h (v t) - v t : L2R3) =ᵐ[volume] fun y => g t (y + h) - g t y := by
    filter_upwards [Lp.coeFn_sub (translateL2 h (v t)) (v t), translateL2_ae_eq_of_ae_eq h (hv_ae t ht), hv_ae t ht] with y h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  rw [L2LrNorm_eq_of_ae_eq htr, ← ENNReal.rpow_mul, show (1 / 4 : ℝ) * 8 = 2 by norm_num]
  congr 2; exact lintegral_congr fun y => by rw [Real.rpow_ofNat]

lemma lintegral_add3_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    ∫⁻ x, (f x + g x + h x) ∂μ = (∫⁻ x, f x ∂μ) + (∫⁻ x, g x ∂μ) + (∫⁻ x, h x ∂μ) := by
  have hfg : AEMeasurable (fun x => f x + g x) μ := hf.add hg
  rw [lintegral_add_left' hfg, lintegral_add_left' hf]

lemma b8s_setLIntegral_tri3 {c d : ℝ} {f g₁ g₂ g₃ : ℝ → R3 → ℂ} {v v₁ v₂ v₃ : ℝ → L2R3}
    (hv : ∀ t ∈ Icc c d, v t = v₁ t + v₂ t + v₃ t)
    (hf : ∀ t ∈ Icc c d, (v t : R3 → ℂ) =ᵐ[volume] f t)
    (hg1 : ∀ t ∈ Icc c d, (v₁ t : R3 → ℂ) =ᵐ[volume] g₁ t)
    (hg2 : ∀ t ∈ Icc c d, (v₂ t : R3 → ℂ) =ᵐ[volume] g₂ t)
    (hg3 : ∀ t ∈ Icc c d, (v₃ t : R3 → ℂ) =ᵐ[volume] g₃ t)
    (hv1_sm : AEStronglyMeasurable v₁ (volume.restrict (Icc c d)))
    (hv2_sm : AEStronglyMeasurable v₂ (volume.restrict (Icc c d))) :
    ∫⁻ t in Icc c d, ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) * (∫⁻ y : R3, ENNReal.ofReal (‖f t (y + h) - f t y‖ ^ 4)) ^ (2 : ℝ) ≤
      ENNReal.ofReal (3 ^ 8) *
        ((∫⁻ t in Icc c d, ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) * (∫⁻ y : R3, ENNReal.ofReal (‖g₁ t (y + h) - g₁ t y‖ ^ 4)) ^ (2 : ℝ)) +
         (∫⁻ t in Icc c d, ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) * (∫⁻ y : R3, ENNReal.ofReal (‖g₂ t (y + h) - g₂ t y‖ ^ 4)) ^ (2 : ℝ)) +
         (∫⁻ t in Icc c d, ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) * (∫⁻ y : R3, ENNReal.ofReal (‖g₃ t (y + h) - g₃ t y‖ ^ 4)) ^ (2 : ℝ))) := by
  have ham1 := b8s_am_L2 hv1_sm hg1
  have ham2 := b8s_am_L2 hv2_sm hg2
  refine (setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall fun t ht =>
    b8s_tri3 _ _ _ _ _ _ _ _ (hv t ht) (hf t ht) (hg1 t ht) (hg2 t ht) (hg3 t ht))).trans (le_of_eq ?_)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add3_ae ham1 ham2]

end B8Helpers

end ResidualFeProof

set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1_H1_R1_H4_R4_H2_R1_H1_R1.H2 := by
  open MeasureTheory Set Filter Real FourierTransform NLSCritical Complex Function EuclideanSpace
    ResidualFeProof in
  open scoped ENNReal ContDiff InnerProductSpace Laplacian Topology in
  intro ⟨C_h10, hCh10_pos, hh10_raw⟩
  have hU_eq : ∀ (ψ : SchwartzMap R3 ℂ) (τ : ℝ) (x : R3),
      fourierInv (fun ξ => exp ((-(4 * π ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * I) * fourier (ψ : R3 → ℂ) ξ) x =
        schrodSchwartz ψ τ x := fun ψ τ x => by
    rw [Real.fourierInv_eq]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only [schrodMult]
    rw [SchwartzMap.fourier_coe]
  have h_h10 : ∀ (T : ℝ), 0 < T → ∀ (φ : SchwartzMap R3 ℂ),
      (∫⁻ t in Icc (-T) T, (L2LrNorm (10 / 3) (schrodL2 t (φ.toLp 2 volume))) ^ (10 / 3 : ℝ)) ^ (1 / (10 / 3 : ℝ)) ≤
        ENNReal.ofReal C_h10 * ENNReal.ofReal ‖φ.toLp 2 volume‖ := fun T hT φ => by
    have h1 := hh10_raw T hT φ
    have hlhs : (∫⁻ t in Icc (-T) T, (L2LrNorm (10 / 3) (schrodL2 t (φ.toLp 2 volume))) ^ (10 / 3 : ℝ)) ^ (1 / (10 / 3 : ℝ)) =
        (∫⁻ t in Icc (-T) T, ∫⁻ x : R3, ENNReal.ofReal (‖fourierInv (fun ξ => exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * I) * fourier (φ : R3 → ℂ) ξ) x‖ ^ (10 / 3 : ℝ))) ^ (3 / 10 : ℝ) := by
      rw [show (1 : ℝ) / (10 / 3) = 3 / 10 by norm_num]
      congr 1; refine setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_
      rw [L2LrNorm_eq_of_ae_eq (schrodSchwartz_ae_eq φ t), ← ENNReal.rpow_mul,
        one_div_mul_cancel (by norm_num), ENNReal.rpow_one]
      exact lintegral_congr fun x => by rw [hU_eq φ t x]
    have hrhs : ENNReal.ofReal ‖φ.toLp 2 volume‖ = (∫⁻ x : R3, ENNReal.ofReal (‖φ x‖ ^ 2)) ^ (1 / 2 : ℝ) := by
      have h2 : eLpNorm (φ.toLp 2 volume : R3 → ℂ) 2 volume =
          (∫⁻ x : R3, ENNReal.ofReal (‖φ x‖ ^ 2)) ^ (1 / 2 : ℝ) := by
        rw [eLpNorm_congr_ae (SchwartzMap.coeFn_toLp φ 2 volume),
          eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
        simp only [ENNReal.toReal_ofNat]
        congr 1; refine lintegral_congr fun x => by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), rpow_two]
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), h2]
    rw [hlhs, hrhs]; exact h1
  refine ⟨3 ^ 8, by norm_num, ?_⟩
  intro l hl s u0 hu0_cd hu0_s a b t₁ t₂ ha hab hb ht₁ ht₂ ⟨M6, hM6_pos, hL6⟩ hL10_u0 _G _W hsum_fin D hD_mm hD_weak
  have hsub_l : Icc a b ⊆ Icc (-l) l := Icc_subset_Icc ha hb
  let Res : ℝ → R3 → ℂ := fun τ z =>
    Complex.I * deriv (fun r => u0 r z) τ + Δ (u0 τ) z - ((‖u0 τ z‖ ^ 4 : ℝ) : ℂ) * u0 τ z
  let G : Fin 3 → ℝ → R3 → ℂ := fun k τ y => fderiv ℝ (Res τ) y (single k (1 : ℝ))
  have hG_cont : ∀ k : Fin 3, Continuous (Function.uncurry (G k)) := fun k => continuous_grad_res_of_smooth hu0_cd k
  have hGk_fin : ∀ k : Fin 3, (∫⁻ τ in Icc a b, ∫⁻ y : R3, ENNReal.ofReal (‖G k τ y‖ ^ (10 / 7 : ℝ))) ^ (7 / 10 : ℝ) ≠ ⊤ := fun k => by
    have hk : ∫⁻ τ in Icc a b, ∫⁻ y : R3, ENNReal.ofReal (‖G k τ y‖ ^ (10 / 7 : ℝ)) ≠ ⊤ :=
      (lt_of_le_of_lt (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ k)) (lt_top_iff_ne_top.mpr hsum_fin)).ne
    exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hk).ne
  have hL10_s : ∫⁻ τ in Icc a b, ∫⁻ y : R3, ENNReal.ofReal (‖s.u τ y‖ ^ 10) ≠ ⊤ := by
    have hint_τ : IntegrableOn (fun τ => ∫ x : R3, ‖s.u τ x‖ ^ 10) (Icc a b) volume := s.L10_loc.mono_set hsub_l
    have heq : ∫⁻ τ in Icc a b, ∫⁻ y : R3, ENNReal.ofReal (‖s.u τ y‖ ^ 10) =
        ENNReal.ofReal (∫ τ in Icc a b, ∫ x : R3, ‖s.u τ x‖ ^ 10) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_τ (Eventually.of_forall fun _ => integral_nonneg fun _ => by positivity)]
      refine setLIntegral_congr_fun measurableSet_Icc fun τ hτ => ?_
      obtain ⟨f, hf⟩ := s.schwartz τ (hsub_l hτ)
      have hint_x : Integrable (fun x : R3 => ‖s.u τ x‖ ^ 10) volume := by
        rw [hf]; simpa [Real.rpow_ofNat] using (f.memLp 10 volume).integrable_norm_rpow (by norm_num) (by norm_num)
      exact (ofReal_integral_eq_lintegral_ofReal hint_x (Eventually.of_forall fun _ => by positivity)).symm
    rw [heq]; exact ENNReal.ofReal_ne_top
  let NdiffL2 : ℝ → L2R3 := fun τ =>
    toL2 (fun x => ((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x) - toL2 (fun x => ((‖u0 τ x‖ ^ 4 : ℝ) : ℂ) * u0 τ x)
  have hNdiff_int : IntegrableOn NdiffL2 (Icc a b) volume :=
    (integrableOn_NL_L2_gen (s.smooth.continuousOn.mono (Set.prod_mono_left hsub_l)) (fun τ hτ => s.schwartz τ (hsub_l hτ)) hL10_s).sub
      (integrableOn_NL_L2_gen hu0_cd.continuous.continuousOn (fun τ _ => hu0_s τ) hL10_u0)
  have hNdiff_ae : ∀ τ ∈ Icc a b, (NdiffL2 τ : R3 → ℂ) =ᵐ[volume]
      fun x => ((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x - ((‖u0 τ x‖ ^ 4 : ℝ) : ℂ) * u0 τ x := fun τ hτ => by
    obtain ⟨f1, hf1⟩ := s.schwartz τ (hsub_l hτ); obtain ⟨f0, hf0⟩ := hu0_s τ
    have hm1 : MemLp (fun x => ((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x) 2 volume := by simpa [hf1] using memLp_schwartz_NL f1
    have hm0 : MemLp (fun x => ((‖u0 τ x‖ ^ 4 : ℝ) : ℂ) * u0 τ x) 2 volume := by simpa [hf0] using memLp_schwartz_NL f0
    filter_upwards [Lp.coeFn_sub (toL2 _) (toL2 _), toL2_coeFn hm1, toL2_coeFn hm0] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  -- Define FeL2 t₀ t := schrodL2 (t - t₀) (FeL2₀ t₀) and its measurable representative F t₀ t
  let FeL2 : ℝ → ℝ → L2R3 := fun t₀ t =>
    schrodL2 (t - t₀) (toL2 (s.u t₀) - toL2 (u0 t₀)) -
    schrodL2 (t - t₁) (toL2 (s.u t₁) - toL2 (u0 t₁)) +
    Complex.I • schrodL2 t (∫ τ in t₁..t₀, schrodL2 (-τ) (NdiffL2 τ))
  let F : ℝ → ℝ → R3 → ℂ := fun t₀ t =>
    (Lp.memLp (FeL2 t₀ t)).aestronglyMeasurable.mk (FeL2 t₀ t)
  have hF_ae : ∀ t₀ t, (FeL2 t₀ t : R3 → ℂ) =ᵐ[volume] F t₀ t := fun t₀ t =>
    (Lp.memLp (FeL2 t₀ t)).aestronglyMeasurable.ae_eq_mk
  -- Prove exact L^2 difference identity for ALL t₀ ∈ Icc a b, t : ℝ, h : R3
  have hFe_diff : ∀ t₀ ∈ Icc a b, ∀ (t : ℝ) (h : R3),
      translateL2 h (FeL2 t₀ t) - FeL2 t₀ t =
        Complex.I • ∫ θ in (0 : ℝ)..1, ∑ k : Fin 3, ((h k : ℝ) : ℂ) • translateL2 (θ • h) (toL2 (D k t₀ t)) := by
    intro t₀ ht₀ t h
    set rhs : L2R3 := Complex.I • ∫ θ in (0 : ℝ)..1, ∑ k : Fin 3, ((h k : ℝ) : ℂ) • translateL2 (θ • h) (toL2 (D k t₀ t))
    suffices h0 : (translateL2 h (FeL2 t₀ t) - FeL2 t₀ t) - rhs = 0 from sub_eq_zero.mp h0
    rw [← inner_self_eq_zero (𝕜 := ℂ)]
    have hdense : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure R3)) :=
      SchwartzMap.denseRange_toLpCLM (by norm_num)
    have hcont : Continuous (fun v : L2R3 => inner ℂ v ((translateL2 h (FeL2 t₀ t) - FeL2 t₀ t) - rhs)) :=
      continuous_id.inner continuous_const
    refine congrFun (hdense.equalizer hcont continuous_const (funext fun ψ => ?_)) _
    dsimp only [Function.comp_apply, Function.const_apply]
    rw [show SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure R3) ψ = ψ.toLp 2 volume from rfl,
      inner_sub_right, sub_eq_zero]
    let v : ℝ → R3 → ℂ := fun τ x => (s.u τ (x + h) - u0 τ (x + h)) - (s.u τ x - u0 τ x)
    let Fnl : ℝ → R3 → ℂ := fun τ x =>
      ((((‖s.u τ (x + h)‖ ^ 4 : ℝ) : ℂ) * s.u τ (x + h) - ((‖u0 τ (x + h)‖ ^ 4 : ℝ) : ℂ) * u0 τ (x + h)) -
       (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x - ((‖u0 τ x‖ ^ 4 : ℝ) : ℂ) * u0 τ x))
    let Fres : ℝ → R3 → ℂ := fun τ x => Res τ (x + h) - Res τ x
    let Fsrc : ℝ → R3 → ℂ := fun τ x => Fnl τ x - Fres τ x
    have hv_sm : ContDiffOn ℝ ∞ (Function.uncurry v) (Icc a b ×ˢ univ) := by
      have hs1 : ContDiffOn ℝ ∞ (Function.uncurry s.u) (Icc a b ×ˢ univ) := s.smooth.mono (Set.prod_mono_left hsub_l)
      have hs_sh : ContDiffOn ℝ ∞ (fun p : ℝ × R3 => s.u p.1 (p.2 + h)) (Icc a b ×ˢ univ) :=
        hs1.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)).contDiffOn (fun p hp => ⟨hp.1, Set.mem_univ _⟩)
      have hu_sh : ContDiffOn ℝ ∞ (fun p : ℝ × R3 => u0 p.1 (p.2 + h)) (Icc a b ×ˢ univ) :=
        (hu0_cd.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const))).contDiffOn
      exact (hs_sh.sub hu_sh).sub (hs1.sub hu0_cd.contDiffOn)
    have hv_sch : ∀ τ ∈ Icc a b, ∃ f : SchwartzMap R3 ℂ, v τ = f := fun τ hτ => by
      obtain ⟨fs, hfs⟩ := s.schwartz τ (hsub_l hτ); obtain ⟨fu, hfu⟩ := hu0_s τ
      refine ⟨(schwartzTranslate h fs - schwartzTranslate h fu) - (fs - fu), ?_⟩
      ext x; simp only [v, hfs, hfu, SchwartzMap.sub_apply]; rfl
    have hFnl_cont : ContinuousOn (Function.uncurry Fnl) (Icc a b ×ˢ univ) := by
      have hs1 : ContinuousOn (Function.uncurry s.u) (Icc a b ×ˢ univ) := s.smooth.continuousOn.mono (Set.prod_mono_left hsub_l)
      have hs_sh : ContinuousOn (fun p : ℝ × R3 => s.u p.1 (p.2 + h)) (Icc a b ×ˢ univ) :=
        hs1.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn (fun p hp => ⟨hp.1, Set.mem_univ _⟩)
      have hu1 : ContinuousOn (Function.uncurry u0) (Icc a b ×ˢ univ) := hu0_cd.continuous.continuousOn
      have hu_sh : ContinuousOn (fun p : ℝ × R3 => u0 p.1 (p.2 + h)) (Icc a b ×ˢ univ) :=
        (hu0_cd.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).continuousOn
      have hnl : ∀ {f : ℝ × R3 → ℂ}, ContinuousOn f (Icc a b ×ˢ univ) →
          ContinuousOn (fun p => ((‖f p‖ ^ 4 : ℝ) : ℂ) * f p) (Icc a b ×ˢ univ) := fun hf =>
        (Complex.continuous_ofReal.comp_continuousOn (hf.norm.pow 4)).mul hf
      exact ((hnl hs_sh).sub (hnl hu_sh)).sub ((hnl hs1).sub (hnl hu1))
    have hFres_cont : ContinuousOn (Function.uncurry Fres) (Icc a b ×ˢ univ) := by
      have hRc : Continuous (Function.uncurry Res) := (contDiff_res_of_smooth hu0_cd).continuous
      exact ((hRc.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).sub hRc).continuousOn
    have hFsrc_cont : ContinuousOn (Function.uncurry Fsrc) (Icc a b ×ˢ univ) := hFnl_cont.sub hFres_cont
    have hv_pde : ∀ τ ∈ Ioo a b, ∀ x : R3, Complex.I * deriv (v · x) τ + Δ (v τ) x = Fsrc τ x := by
      intro τ hτ x
      have hτ_icc : τ ∈ Icc a b := Ioo_subset_Icc_self hτ
      have hτ_l : τ ∈ Icc (-l) l := hsub_l hτ_icc
      have hs_diff : ∀ y : R3, DifferentiableAt ℝ (fun r => s.u r y) τ := fun y => by
        have hopen : Ioo (-l) l ×ˢ (Set.univ : Set R3) ∈ 𝓝 (τ, y) :=
          (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨lt_of_le_of_lt ha hτ.1, lt_of_lt_of_le hτ.2 hb⟩, Set.mem_univ y⟩
        exact (((s.smooth.differentiableOn (by simp)).mono (Set.prod_mono_left Ioo_subset_Icc_self)).differentiableAt hopen).comp τ
          ((differentiableAt_id (𝕜 := ℝ) (x := τ)).prodMk (differentiableAt_const (𝕜 := ℝ) (x := τ) y))
      have hu_diff : ∀ y : R3, DifferentiableAt ℝ (fun r => u0 r y) τ := fun y =>
        (hu0_cd.differentiable (by simp) (τ, y)).comp (f := fun r : ℝ => (r, y)) (g := Function.uncurry u0) τ
          ((differentiableAt_id (𝕜 := ℝ) (x := τ)).prodMk (differentiableAt_const (𝕜 := ℝ) (x := τ) y))
      have hdt : deriv (v · x) τ = (deriv (s.u · (x + h)) τ - deriv (u0 · (x + h)) τ) -
          (deriv (s.u · x) τ - deriv (u0 · x) τ) :=
        (((hs_diff (x + h)).hasDerivAt.sub (hu_diff (x + h)).hasDerivAt).sub
          ((hs_diff x).hasDerivAt.sub (hu_diff x).hasDerivAt)).deriv
      have hs_c2 : ContDiff ℝ 2 (s.u τ) := by obtain ⟨fs, hfs⟩ := s.schwartz τ hτ_l; rw [hfs]; exact fs.smooth 2
      have hu_c2 : ContDiff ℝ 2 (u0 τ) := by obtain ⟨fu, hfu⟩ := hu0_s τ; rw [hfu]; exact fu.smooth 2
      have hlap : Δ (v τ) x = (Δ (s.u τ) (x + h) - Δ (u0 τ) (x + h)) - (Δ (s.u τ) x - Δ (u0 τ) x) := by
        have htr_s : ContDiff ℝ 2 (fun y => s.u τ (y + h)) := hs_c2.comp (contDiff_id.add contDiff_const)
        have htr_u : ContDiff ℝ 2 (fun y => u0 τ (y + h)) := hu_c2.comp (contDiff_id.add contDiff_const)
        have hv_eq : v τ = fun y => (s.u τ (y + h) - u0 τ (y + h)) - (s.u τ y - u0 τ y) := rfl
        rw [hv_eq, laplacian_sub_c2 (htr_s.sub htr_u) (hs_c2.sub hu_c2),
          laplacian_sub_c2 htr_s htr_u, laplacian_sub_c2 hs_c2 hu_c2,
          laplacian_translate hs_c2 h x, laplacian_translate hu_c2 h x]
      rw [hdt, hlap]
      have hs1 := s.solution τ hτ_l (x + h); have hs2 := s.solution τ hτ_l x
      dsimp only [Fsrc, Fnl, Fres, Res]; push_cast at hs1 hs2 ⊢; linear_combination hs1 - hs2
    have hv_L6 : ∀ τ ∈ Icc a b, ∫ x : R3, ‖v τ x‖ ^ 6 ≤ 128 * M6 := fun τ hτ => by
      obtain ⟨fs, hfs⟩ := s.schwartz τ (hsub_l hτ); obtain ⟨fu, hfu⟩ := hu0_s τ
      have hw_int : Integrable (fun x : R3 => ‖s.u τ x - u0 τ x‖ ^ 6) volume := by
        have heq : (fun x : R3 => ‖s.u τ x - u0 τ x‖ ^ 6) = fun x => ‖(fs - fu : SchwartzMap R3 ℂ) x‖ ^ 6 := by
          ext x; simp [hfs, hfu]
        rw [heq]; simpa [Real.rpow_ofNat] using ((fs - fu).memLp 6 volume).integrable_norm_rpow (by norm_num) (by norm_num)
      have hw_sh : Integrable (fun x : R3 => ‖s.u τ (x + h) - u0 τ (x + h)‖ ^ 6) volume := hw_int.comp_add_right h
      have hpt6 : ∀ x : R3, ‖v τ x‖ ^ 6 ≤ 64 * (‖s.u τ (x + h) - u0 τ (x + h)‖ ^ 6 + ‖s.u τ x - u0 τ x‖ ^ 6) := fun x => by
        have htri : ‖v τ x‖ ≤ 2 * max ‖s.u τ (x + h) - u0 τ (x + h)‖ ‖s.u τ x - u0 τ x‖ := by
          have := norm_sub_le (s.u τ (x + h) - u0 τ (x + h)) (s.u τ x - u0 τ x)
          linarith [le_max_left ‖s.u τ (x + h) - u0 τ (x + h)‖ ‖s.u τ x - u0 τ x‖,
            le_max_right ‖s.u τ (x + h) - u0 τ (x + h)‖ ‖s.u τ x - u0 τ x‖]
        calc ‖v τ x‖ ^ 6 ≤ (2 * max ‖s.u τ (x + h) - u0 τ (x + h)‖ ‖s.u τ x - u0 τ x‖) ^ 6 :=
              pow_le_pow_left₀ (norm_nonneg _) htri 6
          _ = 64 * (max ‖s.u τ (x + h) - u0 τ (x + h)‖ ‖s.u τ x - u0 τ x‖) ^ 6 := by rw [mul_pow]; norm_num
          _ ≤ 64 * (‖s.u τ (x + h) - u0 τ (x + h)‖ ^ 6 + ‖s.u τ x - u0 τ x‖ ^ 6) := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              rcases max_choice ‖s.u τ (x + h) - u0 τ (x + h)‖ ‖s.u τ x - u0 τ x‖ with hm | hm
              · rw [hm]; linarith [pow_nonneg (norm_nonneg (s.u τ x - u0 τ x)) 6]
              · rw [hm]; linarith [pow_nonneg (norm_nonneg (s.u τ (x + h) - u0 τ (x + h))) 6]
      have hle1 := integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity) ((hw_sh.add hw_int).const_mul 64)
        (Eventually.of_forall hpt6)
      dsimp only [Pi.add_apply] at hle1
      rw [integral_const_mul, integral_add hw_sh hw_int, integral_add_right_eq_self (fun x => ‖s.u τ x - u0 τ x‖ ^ 6) h] at hle1
      have hw6_le : ∫ x : R3, ‖s.u τ x - u0 τ x‖ ^ 6 ≤ M6 := by
        have h1 := hL6 τ hτ
        rw [← ofReal_integral_eq_lintegral_ofReal hw_int (Eventually.of_forall fun _ => by positivity)] at h1
        exact (ENNReal.ofReal_le_ofReal_iff hM6_pos.le).mp h1
      linarith
    have hstep_n : ∀ n : ℕ,
        duhamelF_g v ψ t ((n : ℝ) + 1) t₀ - duhamelF_g v ψ t ((n : ℝ) + 1) t₁ +
          Complex.I * (∫ τ in t₁..t₀, duhamelSrc_g Fnl ψ t ((n : ℝ) + 1) τ) =
        Complex.I * (∫ τ in t₁..t₀, duhamelErr_g v ψ t ((n : ℝ) + 1) τ) +
          Complex.I * (∫ τ in t₁..t₀, duhamelSrc_g Fres ψ t ((n : ℝ) + 1) τ) := fun n => by
      have hR : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
      have heq := duhamel_cutoff_eq_g hv_sm hv_sch hFsrc_cont hv_pde ψ t ht₁ ht₀ hR
      have hsrc_split : ∫ τ in t₁..t₀, duhamelSrc_g Fsrc ψ t ((n : ℝ) + 1) τ =
          (∫ τ in t₁..t₀, duhamelSrc_g Fnl ψ t ((n : ℝ) + 1) τ) -
          (∫ τ in t₁..t₀, duhamelSrc_g Fres ψ t ((n : ℝ) + 1) τ) := by
        have hpt : ∀ τ ∈ Icc a b, duhamelSrc_g Fsrc ψ t ((n : ℝ) + 1) τ =
            duhamelSrc_g Fnl ψ t ((n : ℝ) + 1) τ - duhamelSrc_g Fres ψ t ((n : ℝ) + 1) τ := fun τ hτ => by
          unfold duhamelSrc_g
          have hint_c : ∀ {H : ℝ → R3 → ℂ}, ContinuousOn (Function.uncurry H) (Icc a b ×ˢ univ) →
              Integrable (fun x : R3 => ((cutoffFun ((n : ℝ) + 1) x : ℝ) : ℂ) * starRingEnd ℂ (schrodSchwartz ψ (τ - t) x) * H τ x) volume := fun {H} hH => by
            have hHc : Continuous (H τ) := by
              have h1 : ContinuousOn (fun x : R3 => Function.uncurry H (τ, x)) Set.univ :=
                hH.comp (continuous_const.prodMk continuous_id).continuousOn (fun x _ => ⟨hτ, Set.mem_univ x⟩)
              simpa [continuousOn_univ] using h1
            have hc : Continuous (fun x : R3 => ((cutoffFun ((n : ℝ) + 1) x : ℝ) : ℂ) * starRingEnd ℂ (schrodSchwartz ψ (τ - t) x) * H τ x) :=
              ((Complex.continuous_ofReal.comp (contDiff_cutoffFun _).continuous).mul
                (Complex.continuous_conj.comp (continuous_schrodSchwartz_x ψ (τ - t)))).mul hHc
            exact hc.integrable_of_hasCompactSupport ((((hasCompactSupport_cutoffFun hR).comp_left Complex.ofReal_zero).mul_right).mul_right)
          have hfn : (fun x : R3 => ((cutoffFun ((n : ℝ) + 1) x : ℝ) : ℂ) * starRingEnd ℂ (schrodSchwartz ψ (τ - t) x) * Fsrc τ x) =
              fun x => ((cutoffFun ((n : ℝ) + 1) x : ℝ) : ℂ) * starRingEnd ℂ (schrodSchwartz ψ (τ - t) x) * Fnl τ x -
                ((cutoffFun ((n : ℝ) + 1) x : ℝ) : ℂ) * starRingEnd ℂ (schrodSchwartz ψ (τ - t) x) * Fres τ x := by
            ext x; dsimp only [Fsrc]; ring
          rw [hfn, integral_sub (hint_c hFnl_cont) (hint_c hFres_cont)]
        rw [intervalIntegral.integral_congr fun τ hτ => hpt τ (Set.uIcc_subset_Icc ht₁ ht₀ hτ)]
        exact intervalIntegral.integral_sub
          ((continuousOn_duhamelSrc_g hFnl_cont ψ t hR).mono (Set.uIcc_subset_Icc ht₁ ht₀)).intervalIntegrable
          ((continuousOn_duhamelSrc_g hFres_cont ψ t hR).mono (Set.uIcc_subset_Icc ht₁ ht₀)).intervalIntegrable
      rw [hsrc_split] at heq; linear_combination heq
    have hv_toL2 : ∀ σ ∈ Icc a b, toL2 (v σ) = translateL2 h (toL2 (s.u σ) - toL2 (u0 σ)) - (toL2 (s.u σ) - toL2 (u0 σ)) := fun σ hσ => by
      obtain ⟨fv, hfv⟩ := hv_sch σ hσ; obtain ⟨fs, hfs⟩ := s.schwartz σ (hsub_l hσ); obtain ⟨fu, hfu⟩ := hu0_s σ
      have hmv : MemLp (v σ) 2 volume := by rw [hfv]; exact fv.memLp 2 volume
      have hms : MemLp (s.u σ) 2 volume := by rw [hfs]; exact fs.memLp 2 volume
      have hmu : MemLp (u0 σ) 2 volume := by rw [hfu]; exact fu.memLp 2 volume
      have hsub_ae : ((toL2 (s.u σ) - toL2 (u0 σ) : L2R3) : R3 → ℂ) =ᵐ[volume] fun x => s.u σ x - u0 σ x := by
        filter_upwards [Lp.coeFn_sub (toL2 (s.u σ)) (toL2 (u0 σ)), toL2_coeFn hms, toL2_coeFn hmu] with x h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]
      ext1
      filter_upwards [toL2_coeFn hmv, Lp.coeFn_sub (translateL2 h (toL2 (s.u σ) - toL2 (u0 σ))) (toL2 (s.u σ) - toL2 (u0 σ)),
        translateL2_ae_eq_of_ae_eq h hsub_ae, hsub_ae] with x h1 h2 h3 h4
      rw [h1, h2, Pi.sub_apply, h3, h4]
    have hFnl_L2_int : IntegrableOn (fun τ => translateL2 h (NdiffL2 τ) - NdiffL2 τ) (Icc a b) volume :=
      ((translateL2 h).toContinuousLinearMap.integrable_comp hNdiff_int).sub hNdiff_int
    have hFnl_L2_ae : ∀ τ ∈ Icc a b, ((translateL2 h (NdiffL2 τ) - NdiffL2 τ : L2R3) : R3 → ℂ) =ᵐ[volume] Fnl τ := fun τ hτ => by
      filter_upwards [Lp.coeFn_sub (translateL2 h (NdiffL2 τ)) (NdiffL2 τ),
        translateL2_ae_eq_of_ae_eq h (hNdiff_ae τ hτ), hNdiff_ae τ hτ] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    have hlim_lhs : Tendsto (fun n : ℕ =>
        duhamelF_g v ψ t ((n : ℝ) + 1) t₀ - duhamelF_g v ψ t ((n : ℝ) + 1) t₁ +
          Complex.I * (∫ τ in t₁..t₀, duhamelSrc_g Fnl ψ t ((n : ℝ) + 1) τ))
        atTop (𝓝 (inner ℂ (ψ.toLp 2 volume) (translateL2 h (FeL2 t₀ t) - FeL2 t₀ t))) := by
      have hL1 := duhamel_F_tendsto_g hv_sch ψ t ht₀
      have hL2 := duhamel_F_tendsto_g hv_sch ψ t ht₁
      have hL3 := (duhamel_L2_tendsto_g hFnl_cont hFnl_L2_int hFnl_L2_ae ψ t ht₁ ht₀).const_mul Complex.I
      have hsum := (hL1.sub hL2).add hL3
      have hval : inner ℂ (schrodL2 (t₀ - t) (ψ.toLp 2 volume)) (toL2 (v t₀)) -
          inner ℂ (schrodL2 (t₁ - t) (ψ.toLp 2 volume)) (toL2 (v t₁)) +
          Complex.I * inner ℂ (ψ.toLp 2 volume) (schrodL2 t (∫ τ in t₁..t₀, schrodL2 (-τ) (translateL2 h (NdiffL2 τ) - NdiffL2 τ))) =
          inner ℂ (ψ.toLp 2 volume) (translateL2 h (FeL2 t₀ t) - FeL2 t₀ t) := by
        rw [hv_toL2 t₀ ht₀, hv_toL2 t₁ ht₁]
        have h1 : inner ℂ (schrodL2 (t₀ - t) (ψ.toLp 2 volume))
              (translateL2 h (toL2 (s.u t₀) - toL2 (u0 t₀)) - (toL2 (s.u t₀) - toL2 (u0 t₀))) =
            inner ℂ (ψ.toLp 2 volume)
              (translateL2 h (schrodL2 (t - t₀) (toL2 (s.u t₀) - toL2 (u0 t₀))) -
               schrodL2 (t - t₀) (toL2 (s.u t₀) - toL2 (u0 t₀))) := by
          rw [inner_schrodL2, show -(t₀ - t) = t - t₀ by ring, map_sub, translateL2_comm_schrodL2]
        have h2 : inner ℂ (schrodL2 (t₁ - t) (ψ.toLp 2 volume))
              (translateL2 h (toL2 (s.u t₁) - toL2 (u0 t₁)) - (toL2 (s.u t₁) - toL2 (u0 t₁))) =
            inner ℂ (ψ.toLp 2 volume)
              (translateL2 h (schrodL2 (t - t₁) (toL2 (s.u t₁) - toL2 (u0 t₁))) -
               schrodL2 (t - t₁) (toL2 (s.u t₁) - toL2 (u0 t₁))) := by
          rw [inner_schrodL2, show -(t₁ - t) = t - t₁ by ring, map_sub, translateL2_comm_schrodL2]
        have h3 : schrodL2 t (∫ τ in t₁..t₀, schrodL2 (-τ) (translateL2 h (NdiffL2 τ) - NdiffL2 τ)) =
            translateL2 h (schrodL2 t (∫ τ in t₁..t₀, schrodL2 (-τ) (NdiffL2 τ))) -
            schrodL2 t (∫ τ in t₁..t₀, schrodL2 (-τ) (NdiffL2 τ)) := by
          have hint1 : IntervalIntegrable (fun τ => schrodL2 (-τ) (NdiffL2 τ)) volume t₁ t₀ :=
            (integrableOn_schrodL2_neg (hNdiff_int.mono_set (Set.uIcc_subset_Icc ht₁ ht₀))).intervalIntegrable
          have hint2 : IntervalIntegrable (fun τ => translateL2 h (schrodL2 (-τ) (NdiffL2 τ))) volume t₁ t₀ :=
            IntegrableOn.intervalIntegrable ((translateL2 h).toContinuousLinearMap.integrable_comp
              (integrableOn_schrodL2_neg (hNdiff_int.mono_set (Set.uIcc_subset_Icc ht₁ ht₀))))
          have hfn : (fun τ => schrodL2 (-τ) (translateL2 h (NdiffL2 τ) - NdiffL2 τ)) =
              fun τ => translateL2 h (schrodL2 (-τ) (NdiffL2 τ)) - schrodL2 (-τ) (NdiffL2 τ) := by
            ext τ; rw [map_sub, translateL2_comm_schrodL2]
          have hcomm_tr : ∫ τ in t₁..t₀, translateL2 h (schrodL2 (-τ) (NdiffL2 τ)) =
              translateL2 h (∫ τ in t₁..t₀, schrodL2 (-τ) (NdiffL2 τ)) :=
            (translateL2 h).toContinuousLinearMap.intervalIntegral_comp_comm hint1
          rw [hfn, intervalIntegral.integral_sub hint2 hint1, map_sub, hcomm_tr, translateL2_comm_schrodL2]
        rw [h1, h2, h3, ← inner_smul_right, ← inner_sub_right, ← inner_add_right]
        congr 1; dsimp only [FeL2]; simp only [map_add, map_sub, map_smul, smul_sub, smul_add]; abel
      rwa [hval] at hsum
    have hlim_err : Tendsto (fun n : ℕ => Complex.I * (∫ τ in t₁..t₀, duhamelErr_g v ψ t ((n : ℝ) + 1) τ))
        atTop (𝓝 0) := by
      simpa using (duhamel_Err_tendsto_g hv_sm.continuousOn hv_sch (by positivity) hv_L6 ψ t ht₁ ht₀).const_mul Complex.I
    have hDw_L2 : ∀ (k : Fin 3) (φ : SchwartzMap R3 ℂ) (v' : R3),
        inner ℂ (φ.toLp 2 volume) (translateL2 v' (toL2 (D k t₀ t))) =
          ∫ τ in t₁..t₀, ∫ x : R3, starRingEnd ℂ (schrodSchwartz φ (τ - t) x) * G k τ (x + v') := fun k φ v' => by
      have hw := hD_weak k φ v' t₀ ht₀ t
      rw [L2.inner_def]
      have hlhs : ∫ x : R3, inner ℂ ((φ.toLp 2 volume : R3 → ℂ) x) ((translateL2 v' (toL2 (D k t₀ t)) : R3 → ℂ) x) =
          ∫ x : R3, star (φ x) * D k t₀ t (x + v') := by
        refine integral_congr_ae ?_
        filter_upwards [SchwartzMap.coeFn_toLp φ 2 volume,
          translateL2_ae_eq_of_ae_eq v' (toL2_coeFn (hD_mm k t₀ ht₀ t).2)] with x h1 h2
        rw [h1, h2, RCLike.inner_apply, Complex.star_def, mul_comm]
      rw [hlhs, hw]
      refine intervalIntegral.integral_congr fun τ _ => integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [Complex.star_def, hU_eq φ (τ - t) x]
    have hlim_fres : Tendsto (fun n : ℕ => ∫ τ in t₁..t₀, duhamelSrc_g Fres ψ t ((n : ℝ) + 1) τ)
        atTop (𝓝 (inner ℂ (ψ.toLp 2 volume)
          (∫ θ in (0 : ℝ)..1, ∑ k : Fin 3, ((h k : ℝ) : ℂ) • translateL2 (θ • h) (toL2 (D k t₀ t))))) :=
      duhamel_Fres_tendsto t hab ht₁ ht₀ hCh10_pos h_h10 (contDiff_res_of_smooth hu0_cd)
        (fun _ _ _ => rfl) hG_cont hGk_fin hDw_L2 ψ h
    have hlim_rhs : Tendsto (fun n : ℕ =>
        Complex.I * (∫ τ in t₁..t₀, duhamelErr_g v ψ t ((n : ℝ) + 1) τ) +
          Complex.I * (∫ τ in t₁..t₀, duhamelSrc_g Fres ψ t ((n : ℝ) + 1) τ))
        atTop (𝓝 (inner ℂ (ψ.toLp 2 volume) rhs)) := by
      have h1 := hlim_err.add (hlim_fres.const_mul Complex.I)
      simpa [rhs, inner_smul_right] using h1
    exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun n => (hstep_n n).symm)
  -- W t₀ t := U (t - t₀) (s.u t₀ - u0 t₀) agrees a.e. with schrodL2 (t - t₀) (toL2 (s.u t₀) - toL2 (u0 t₀))!
  have hW_ae : ∀ t₀ ∈ Icc a b, ∀ t : ℝ,
      (schrodL2 (t - t₀) (toL2 (s.u t₀) - toL2 (u0 t₀)) : R3 → ℂ) =ᵐ[volume]
        fourierInv (fun ξ => exp ((-(4 * π ^ 2 * (t - t₀) * ‖ξ‖ ^ 2) : ℝ) * I) * fourier (fun y => s.u t₀ y - u0 t₀ y) ξ) := by
    intro t₀ ht₀ t
    obtain ⟨fs, hfs⟩ := s.schwartz t₀ (hsub_l ht₀); obtain ⟨fu, hfu⟩ := hu0_s t₀
    have heq_fn : (fun y : R3 => s.u t₀ y - u0 t₀ y) = ((fs - fu : SchwartzMap R3 ℂ) : R3 → ℂ) := by
      ext y; simp [hfs, hfu]
    have hto : toL2 (s.u t₀) - toL2 (u0 t₀) = (fs - fu : SchwartzMap R3 ℂ).toLp 2 volume := by
      ext1
      filter_upwards [Lp.coeFn_sub (toL2 (s.u t₀)) (toL2 (u0 t₀)),
        toL2_coeFn (f := s.u t₀) (by rw [hfs]; exact fs.memLp 2 volume),
        toL2_coeFn (f := u0 t₀) (by rw [hfu]; exact fu.memLp 2 volume),
        SchwartzMap.coeFn_toLp (fs - fu) 2 volume] with y h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, h4, hfs, hfu]; rfl
    rw [hto, heq_fn]
    exact (schrodSchwartz_ae_eq (fs - fu) (t - t₀)).trans (Eventually.of_forall fun x => (hU_eq (fs - fu) (t - t₀) x).symm)
  -- Continuous L^2 curve for free wave and retarded Duhamel
  have hW_cont : ∀ t₀ ∈ Icc a b, Continuous (fun t : ℝ => schrodL2 (t - t₀) (toL2 (s.u t₀) - toL2 (u0 t₀))) := fun t₀ _ => by
    have heq : (fun t : ℝ => schrodL2 (t - t₀) (toL2 (s.u t₀) - toL2 (u0 t₀))) =
        fun t => schrodL2 t (schrodL2 (-t₀) (toL2 (s.u t₀) - toL2 (u0 t₀))) := by
      ext t; rw [schrodL2_comp, sub_eq_add_neg]
    rw [heq]; exact continuousOn_univ.mp (continuousOn_schrodL2_comp (s := Set.univ) continuousOn_const)
  refine ⟨F, ?_, ?_, ?_⟩
  · -- (1) Measurability and pointwise gradient bound for F t₀ t
    intro t₀ ht₀ t
    refine ⟨(Lp.memLp (FeL2 t₀ t)).aestronglyMeasurable.stronglyMeasurable_mk.measurable, fun h => ?_⟩
    have htr : ((translateL2 h (FeL2 t₀ t) - FeL2 t₀ t : L2R3) : R3 → ℂ) =ᵐ[volume] fun y => F t₀ t (y + h) - F t₀ t y := by
      filter_upwards [Lp.coeFn_sub (translateL2 h (FeL2 t₀ t)) (FeL2 t₀ t),
        translateL2_ae_eq_of_ae_eq h (hF_ae t₀ t), hF_ae t₀ t] with y h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    have hae_le := ae_norm_integral_translateL2_le h (fun k => ((h k : ℝ) : ℂ)) (fun k => toL2 (D k t₀ t))
      (fun k => D k t₀ t) (fun k => (hD_mm k t₀ ht₀ t).1) (fun k => toL2_coeFn (hD_mm k t₀ ht₀ t).2)
    have hI_ae : ((translateL2 h (FeL2 t₀ t) - FeL2 t₀ t : L2R3) : R3 → ℂ) =ᵐ[volume]
        fun y => Complex.I * ((∫ θ in (0 : ℝ)..1, ∑ k : Fin 3, ((h k : ℝ) : ℂ) • translateL2 (θ • h) (toL2 (D k t₀ t)) : L2R3) : R3 → ℂ) y := by
      rw [hFe_diff t₀ ht₀ t h]
      exact (Lp.coeFn_smul Complex.I (∫ θ in (0 : ℝ)..1, ∑ k : Fin 3, ((h k : ℝ) : ℂ) • translateL2 (θ • h) (toL2 (D k t₀ t)))).mono
        fun y hy => by rw [Pi.smul_apply, smul_eq_mul] at hy; exact hy
    filter_upwards [htr, hI_ae, hae_le] with y h1 h2 h3
    rw [← h1, h2, norm_mul, Complex.norm_I, one_mul]
    refine h3.trans ?_
    have hpt_θ : ∀ θ : ℝ, ∑ k : Fin 3, ENNReal.ofReal (‖((h k : ℝ) : ℂ)‖ * ‖D k t₀ t (y + θ • h)‖) ≤
        ENNReal.ofReal ‖h‖ * ∑ k : Fin 3, ENNReal.ofReal ‖D k t₀ t (y + θ • h)‖ := fun θ => by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [ENNReal.ofReal_mul (norm_nonneg _), Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) h k)) le_rfl
    refine (setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall fun θ _ => hpt_θ θ)).trans (le_of_eq ?_)
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  · -- (2) Retarded B8 split on [c, d]
    intro c d hac hcd hdb ht1_cd
    have hsub_ab : Icc c d ⊆ Icc a b := Icc_subset_Icc hac hdb
    have hsub_cl : Icc c d ⊆ Icc (-l) l := hsub_ab.trans hsub_l
    have hNd_cont : ContinuousOn (fun t : ℝ => -Complex.I • schrodL2 t (∫ τ in t₁..t, schrodL2 (-τ) (NdiffL2 τ))) (Icc c d) := by
      have hi : IntegrableOn (fun τ => schrodL2 (-τ) (NdiffL2 τ)) (Icc a b) volume := integrableOn_schrodL2_neg hNdiff_int
      let f0 : ℝ → L2R3 := (Icc a b).indicator (fun τ => schrodL2 (-τ) (NdiffL2 τ))
      have hf0 : Integrable f0 volume := (integrable_indicator_iff measurableSet_Icc).mpr hi
      have hVc : ContinuousOn (fun t : ℝ => ∫ τ in t₁..t, schrodL2 (-τ) (NdiffL2 τ)) (Icc c d) := by
        refine (intervalIntegral.continuous_primitive (fun _ _ => hf0.intervalIntegrable) t₁).continuousOn.congr fun t ht => ?_
        refine intervalIntegral.integral_congr fun τ hτ => ?_
        exact (Set.indicator_of_mem (Set.uIcc_subset_Icc ht₁ (hsub_ab ht) hτ) (fun τ => schrodL2 (-τ) (NdiffL2 τ))).symm
      exact (continuousOn_schrodL2_comp hVc).const_smul (-Complex.I)
    have hmain := b8s_setLIntegral_tri3 (c := c) (d := d)
      (v := fun t => toL2 (s.u t) - toL2 (u0 t))
      (v₁ := fun t => schrodL2 (t - t₁) (toL2 (s.u t₁) - toL2 (u0 t₁)))
      (v₂ := fun t => -Complex.I • schrodL2 t (∫ τ in t₁..t, schrodL2 (-τ) (NdiffL2 τ)))
      (v₃ := fun t => FeL2 t t)
      (fun t _ => by dsimp only [FeL2]; rw [sub_self, schrodL2_zero, neg_smul]; abel)
      (fun t ht => by
        obtain ⟨fs, hfs⟩ := s.schwartz t (hsub_l (hsub_ab ht)); obtain ⟨fu, hfu⟩ := hu0_s t
        filter_upwards [Lp.coeFn_sub (toL2 (s.u t)) (toL2 (u0 t)),
          toL2_coeFn (f := s.u t) (by rw [hfs]; exact fs.memLp 2 volume),
          toL2_coeFn (f := u0 t) (by rw [hfu]; exact fu.memLp 2 volume)] with y h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3])
      (fun t _ => hW_ae t₁ ht₁ t)
      (fun t ht => (nd_pointwise_ae_eq_Nduh hab ht₁ (hsub_ab ht) t
        (s.smooth.continuousOn.mono (Set.prod_mono_left hsub_l)) hu0_cd.continuous.continuousOn
        (fun τ hτ => s.schwartz τ (hsub_l hτ)) (fun τ _ => hu0_s τ) hNdiff_int hNdiff_ae).symm)
      (fun t _ => hF_ae t t)
      ((hW_cont t₁ ht₁).aestronglyMeasurable.mono_measure Measure.restrict_le_self)
      (hNd_cont.aestronglyMeasurable measurableSet_Icc)
    exact hmain.trans (mul_le_mul' le_rfl (add_le_add (add_le_add (lintegral_mono_set hsub_cl) le_rfl) le_rfl))
  · -- (3) Free wave B8 split on [-l, l]
    have hNd_free_cont : Continuous (fun t : ℝ => -Complex.I • schrodL2 t (∫ τ in t₁..t₂, schrodL2 (-τ) (NdiffL2 τ))) :=
      (continuousOn_univ.mp (continuousOn_schrodL2_comp (s := Set.univ) continuousOn_const)).const_smul (-Complex.I)
    exact b8s_setLIntegral_tri3 (c := -l) (d := l)
      (v := fun t => schrodL2 (t - t₂) (toL2 (s.u t₂) - toL2 (u0 t₂)))
      (v₁ := fun t => schrodL2 (t - t₁) (toL2 (s.u t₁) - toL2 (u0 t₁)))
      (v₂ := fun t => -Complex.I • schrodL2 t (∫ τ in t₁..t₂, schrodL2 (-τ) (NdiffL2 τ)))
      (v₃ := fun t => FeL2 t₂ t)
      (fun t _ => by dsimp only [FeL2]; rw [neg_smul]; abel)
      (fun t _ => hW_ae t₂ ht₂ t)
      (fun t _ => hW_ae t₁ ht₁ t)
      (fun t _ => (nd_pointwise_ae_eq_Nduh hab ht₁ ht₂ t
        (s.smooth.continuousOn.mono (Set.prod_mono_left hsub_l)) hu0_cd.continuous.continuousOn
        (fun τ hτ => s.schwartz τ (hsub_l hτ)) (fun τ _ => hu0_s τ) hNdiff_int hNdiff_ae).symm)
      (fun t _ => hF_ae t₂ t)
      ((hW_cont t₁ ht₁).aestronglyMeasurable.mono_measure Measure.restrict_le_self)
      (hNd_free_cont.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
