import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1

/-!
# Proof of `NLSCritical.NLS_apriori.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2`

Automatic frame orthogonality, `Wbd` preservation, and 3-term orthogonal energy decoupling
(`Keraani.R1.H2`) for the 3D energy-critical defocusing nonlinear Schrodinger equation.
Credit: @ssydyc2
-/
open MeasureTheory Filter Set Real Complex
open scoped Topology ENNReal NNReal
open Filter.Eventually (of_forall)
open EuclideanSpace (single)
open Function (uncurry)
open ENNReal (ofReal_rpow_of_nonneg ofReal_ne_top ofReal_le_ofReal ofReal_toReal ofReal_pos ofReal_le_ofReal_iff ofReal_lt_ofReal_iff ofReal_lt_top toReal_ofReal toReal_nonneg toReal_pos toReal_mul toReal_pow toReal_rpow lintegral_mul_le_Lp_mul_Lq mul_rpow_of_nonneg zero_rpow_of_pos top_rpow_of_pos)

namespace NLSCriticalKeraaniH2Proof

section SchrodingerPropagator

open EuclideanGeometry FourierTransform
open scoped RealInnerProductSpace InnerProductSpace

abbrev R3 := EuclideanSpace ℝ (Fin 3)
noncomputable abbrev L2R3 := Lp (α := R3) ℂ 2 (volume : Measure R3)

noncomputable def schrodMult (t : ℝ) (ξ : R3) : ℂ :=
 Complex.exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I)

lemma norm_schrodMult (t : ℝ) (ξ : R3) : ‖schrodMult t ξ‖ = 1 := by
 unfold schrodMult
 exact Complex.norm_exp_ofReal_mul_I _

lemma measurable_schrodMult (t : ℝ) : Measurable (schrodMult t) := by
 unfold schrodMult
 exact Complex.continuous_exp.measurable.comp
  ((continuous_ofReal.measurable.comp
   ((measurable_const.mul (continuous_norm.measurable.pow_const 2)).neg)).mul measurable_const)

lemma continuous_schrodMult (t : ℝ) : Continuous (schrodMult t) := by
 unfold schrodMult
 exact Complex.continuous_exp.comp
  ((continuous_ofReal.comp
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
 ·exact (measurable_schrodMult t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
 ·exact of_forall fun ξ => by rw [norm_mul, norm_schrodMult, one_mul]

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
  refine eLpNorm_congr_norm_ae (of_forall fun ξ => ?_)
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

noncomputable def schrodFun (t : ℝ) (f : R3 → ℂ) : R3 → ℂ :=
 if h : MemLp f 2 volume then (schrodL2 t (h.toLp f) : R3 → ℂ) else 0

lemma schrodFun_of_memLp (t : ℝ) {f : R3 → ℂ} (hf : MemLp f 2 volume) :
  schrodFun t f = (schrodL2 t (hf.toLp f) : R3 → ℂ) := by
 simp [schrodFun, hf]

lemma aestronglyMeasurable_schrodFun (t : ℝ) (f : R3 → ℂ) :
  AEStronglyMeasurable (schrodFun t f) volume := by
 by_cases h : MemLp f 2 volume
 ·rw [schrodFun_of_memLp t h]; exact Lp.aestronglyMeasurable _
 ·simp [schrodFun, h]; exact aestronglyMeasurable_zero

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
   rw [← ofReal_norm, ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
    rpow_two]
  have hfin : eLpNorm (g : R3 → ℂ) 2 volume ≠ ⊤ := Lp.eLpNorm_ne_top g
  rw [he, ENNReal.ofReal_pow toReal_nonneg, ofReal_toReal hfin,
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

lemma norm_fourierChar_coe (r : ℝ) : ‖(fourierChar r : ℂ)‖ = 1 :=
 mem_sphere_zero_iff_norm.mp (fourierChar r).2

lemma fourierL2_eq_ae_fourier {f : R3 → ℂ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
  ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) =ᵐ[volume] 𝓕 f := by
 have hFf_cont : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
  continuous_fourierChar (innerSL ℝ).continuous₂ hf1
 have hFf_bdd : ∀ ξ, ‖𝓕 f ξ‖ ≤ ∫ x, ‖f x‖ := fun ξ => by
  rw [Real.fourier_eq]
  calc ‖∫ x, fourierChar (-⟪x, ξ⟫_ℝ) • f x‖
    ≤ ∫ x, ‖fourierChar (-⟪x, ξ⟫_ℝ) • f x‖ := norm_integral_le_integral_norm _
   _ = ∫ x, ‖f x‖ := by
     refine integral_congr_ae (of_forall fun x => ?_)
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
    ∫ ξ, fourierChar (-⟪x, ξ⟫_ℝ) • (g ξ : ℂ) := fun x => by
   rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
   rw [← integral_conj]
   refine integral_congr_ae (of_forall fun ξ => ?_)
   simp only [Circle.smul_def, smul_eq_mul, map_mul, hψ_real]
   congr 1
   rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
   congr 1; simp [real_inner_comm x ξ, mul_comm, map_ofNat]
  simp_rw [hconj_finv]
  have hprod_int : Integrable (uncurry fun x ξ : R3 =>
    (fourierChar (-⟪x, ξ⟫_ℝ) • (g ξ : ℂ)) * f x) (volume.prod volume) := by
   have hm : AEStronglyMeasurable (uncurry fun x ξ : R3 =>
     (fourierChar (-⟪x, ξ⟫_ℝ) • (g ξ : ℂ)) * f x) (volume.prod volume) := by
    have hc1 : Continuous (fun p : R3 × R3 => fourierChar (-⟪p.1, p.2⟫_ℝ) • (g p.2 : ℂ)) :=
     (continuous_fourierChar.comp (continuous_inner.neg)).smul
      (continuous_ofReal.comp (hg_smth.continuous.comp continuous_snd))
    exact hc1.aestronglyMeasurable.mul (hf1.aestronglyMeasurable.comp_fst)
   have hdom : Integrable (uncurry fun x ξ : R3 => ‖f x‖ * ‖(g ξ : ℂ)‖) (volume.prod volume) :=
    hf1.norm.mul_prod (ψ.integrable.norm)
   refine hdom.mono' hm (of_forall fun ⟨x, ξ⟩ => ?_)
   simp [uncurry, Circle.smul_def, norm_fourierChar_coe, mul_comm]
  have hfub : ∫ x, (∫ ξ, fourierChar (-⟪x, ξ⟫_ℝ) • (g ξ : ℂ)) * f x =
    ∫ ξ, (g ξ : ℂ) * 𝓕 f ξ := by
   have hpull : ∀ x, (∫ ξ, fourierChar (-⟪x, ξ⟫_ℝ) • (g ξ : ℂ)) * f x =
     ∫ ξ, (fourierChar (-⟪x, ξ⟫_ℝ) • (g ξ : ℂ)) * f x :=
    fun x => (integral_mul_const _ _).symm
   simp_rw [hpull]
   rw [integral_integral_swap hprod_int]
   refine integral_congr_ae (of_forall fun ξ => ?_)
   dsimp only
   rw [Real.fourier_eq, ← integral_const_mul]
   refine integral_congr_ae (of_forall fun x => ?_)
   simp only [Circle.smul_def, smul_eq_mul]; ring
  rw [hfub]
  refine integral_congr_ae (of_forall fun ξ => ?_)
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
  refine h1.congr (of_forall fun ξ => ?_)
  dsimp only; rw [hψ_apply, Complex.real_smul]
 have hint2 : Integrable (fun ξ => g ξ • 𝓕 f ξ) volume := by
  refine (ψ.integrable.norm.const_mul (∫ x, ‖f x‖)).mono' ?_ ?_
  ·exact (hg_smth.continuous.smul hFf_cont).aestronglyMeasurable
  ·exact of_forall fun ξ => by
    rw [norm_smul, norm_eq_abs, hψ_apply, norm_real, norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hFf_bdd ξ) (abs_nonneg _)
 have hsub_eq : ∫ ξ, g ξ • (((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) ξ - 𝓕 f ξ) =
   (∫ ξ, g ξ • ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) ξ) -
   ∫ ξ, g ξ • 𝓕 f ξ := by
  simp_rw [smul_sub]
  exact integral_sub hint1 hint2
 rw [hsub_eq, ← hinner_lhs, hinner_eq, sub_self]

lemma fourierInvL2_eq_ae_fourierInv {g : R3 → ℂ} (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
  (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : L2R3) : R3 → ℂ) =ᵐ[volume] 𝓕⁻ g := by
 have hFg_cont : Continuous (𝓕⁻ g) := VectorFourier.fourierIntegral_continuous
  continuous_fourierChar (innerSL ℝ).continuous₂.neg hg1
 have hFg_bdd : ∀ x, ‖𝓕⁻ g x‖ ≤ ∫ ξ, ‖g ξ‖ := fun x => by
  rw [Real.fourierInv_eq]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (of_forall fun ξ => ?_)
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
    ∫ x, fourierChar ⟪x, ξ⟫_ℝ • (h x : ℂ) := fun ξ => by
   rw [SchwartzMap.fourier_coe, Real.fourier_eq, ← integral_conj]
   refine integral_congr_ae (of_forall fun x => ?_)
   simp only [Circle.smul_def, smul_eq_mul, map_mul, hψ_real]
   congr 1
   rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
   congr 1; simp [mul_comm, map_ofNat]
  simp_rw [hconj_f]
  have hprod_int : Integrable (uncurry fun ξ x : R3 =>
    (fourierChar ⟪x, ξ⟫_ℝ • (h x : ℂ)) * g ξ) (volume.prod volume) := by
   have hm : AEStronglyMeasurable (uncurry fun ξ x : R3 =>
     (fourierChar ⟪x, ξ⟫_ℝ • (h x : ℂ)) * g ξ) (volume.prod volume) := by
    have hc1 : Continuous (fun p : R3 × R3 => fourierChar ⟪p.2, p.1⟫_ℝ • (h p.2 : ℂ)) :=
     (continuous_fourierChar.comp (continuous_inner.comp (continuous_snd.prodMk continuous_fst))).smul
      (continuous_ofReal.comp (hh_smth.continuous.comp continuous_snd))
    exact hc1.aestronglyMeasurable.mul (hg1.aestronglyMeasurable.comp_fst)
   have hdom : Integrable (uncurry fun ξ x : R3 => ‖g ξ‖ * ‖(h x : ℂ)‖) (volume.prod volume) :=
    hg1.norm.mul_prod (ψ.integrable.norm)
   refine hdom.mono' hm (of_forall fun ⟨ξ, x⟩ => ?_)
   simp [uncurry, Circle.smul_def, norm_fourierChar_coe, mul_comm]
  have hfub : ∫ ξ, (∫ x, fourierChar ⟪x, ξ⟫_ℝ • (h x : ℂ)) * g ξ =
    ∫ x, (h x : ℂ) * 𝓕⁻ g x := by
   have hpull : ∀ ξ, (∫ x, fourierChar ⟪x, ξ⟫_ℝ • (h x : ℂ)) * g ξ =
     ∫ x, (fourierChar ⟪x, ξ⟫_ℝ • (h x : ℂ)) * g ξ :=
    fun ξ => (integral_mul_const _ _).symm
   simp_rw [hpull]
   rw [integral_integral_swap hprod_int]
   refine integral_congr_ae (of_forall fun x => ?_)
   dsimp only
   rw [Real.fourierInv_eq, ← integral_const_mul]
   refine integral_congr_ae (of_forall fun ξ => ?_)
   simp only [Circle.smul_def, smul_eq_mul, real_inner_comm ξ x]; ring
  rw [hfub]
  refine integral_congr_ae (of_forall fun x => ?_)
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
  refine h1.congr (of_forall fun x => ?_)
  dsimp only; rw [hψ_apply, Complex.real_smul]
 have hint2 : Integrable (fun x => h x • 𝓕⁻ g x) volume := by
  refine (ψ.integrable.norm.const_mul (∫ ξ, ‖g ξ‖)).mono' ?_ ?_
  ·exact (hh_smth.continuous.smul hFg_cont).aestronglyMeasurable
  ·exact of_forall fun x => by
    rw [norm_smul, norm_eq_abs, hψ_apply, norm_real, norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hFg_bdd x) (abs_nonneg _)
 have hsub_eq : ∫ x, h x • ((((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : L2R3) : R3 → ℂ) x - 𝓕⁻ g x) =
   (∫ x, h x • (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : L2R3) : R3 → ℂ) x) -
   ∫ x, h x • 𝓕⁻ g x := by
  simp_rw [smul_sub]
  exact integral_sub hint1 hint2
 rw [hsub_eq, ← hinner_lhs, hinner_eq, sub_self]

lemma schrodFun_dispersive_L1_Linf {t : ℝ} (ht : t ≠ 0) {f : R3 → ℂ}
  (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
  ∀ᵐ x, ‖schrodFun t f x‖ ≤ (4 * π * |t|) ^ (-(3 / 2 : ℝ)) * ∫ y, ‖f y‖ := by

 have hFf_eq : ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) =ᵐ[volume] 𝓕 f :=
  fourierL2_eq_ae_fourier hf1 hf2
 have hFf_L2 : MemLp (𝓕 f) 2 volume := (Lp.memLp _).ae_eq hFf_eq
 have hFf_cont : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
  continuous_fourierChar (innerSL ℝ).continuous₂ hf1
 have hFf_bdd : ∀ ξ, ‖𝓕 f ξ‖ ≤ ∫ y, ‖f y‖ := fun ξ => by
  rw [Real.fourier_eq]
  calc ‖∫ y, fourierChar (-⟪y, ξ⟫_ℝ) • f y‖
    ≤ ∫ y, ‖fourierChar (-⟪y, ξ⟫_ℝ) • f y‖ := norm_integral_le_integral_norm _
   _ = ∫ y, ‖f y‖ := by
     refine integral_congr_ae (of_forall fun y => ?_)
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
   rw [norm_real, norm_of_nonneg (by positivity)]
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
  Complex.continuous_exp.comp (continuous_const.mul (continuous_ofReal.comp (continuous_norm.pow 2)))
 let g : ℕ → R3 → ℂ := fun n ξ => m n ξ * 𝓕 f ξ
 have hg1 : ∀ n, Integrable (g n) volume := fun n => by
  refine ((hm_int n).norm.const_mul (∫ y, ‖f y‖)).mono' ?_ ?_
  ·exact ((hm_cont n).mul hFf_cont).aestronglyMeasurable
  ·exact of_forall fun ξ => by
    dsimp only [g]
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hFf_bdd ξ) (norm_nonneg _)
 have hg2 : ∀ n, MemLp (g n) 2 volume := fun n => by
  refine hFf_L2.mono ((hm_cont n).mul hFf_cont).aestronglyMeasurable (of_forall fun ξ => ?_)
  dsimp only [g]
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hm_norm_le n ξ)

 have hpoint_bdd : ∀ n x, ‖𝓕⁻ (g n) x‖ ≤ (4 * π * |t|) ^ (-(3 / 2 : ℝ)) * ∫ y, ‖f y‖ := by
  intro n x
  have hprod_int : Integrable (uncurry fun ξ y : R3 =>
    fourierChar ⟪x, ξ⟫_ℝ • (m n ξ * (fourierChar (-⟪y, ξ⟫_ℝ) • f y))) (volume.prod volume) := by
   have hm_meas : AEStronglyMeasurable (uncurry fun ξ y : R3 =>
     fourierChar ⟪x, ξ⟫_ℝ • (m n ξ * (fourierChar (-⟪y, ξ⟫_ℝ) • f y))) (volume.prod volume) := by
    have hc1 : Continuous (fun p : R3 × R3 =>
      fourierChar ⟪x, p.1⟫_ℝ • (m n p.1 * (fourierChar (-⟪p.2, p.1⟫_ℝ) : ℂ))) := by
     have hc_f1 : Continuous (fun p : R3 × R3 => fourierChar ⟪x, p.1⟫_ℝ) :=
      continuous_fourierChar.comp (continuous_const.inner continuous_fst)
     have hc_f2 : Continuous (fun p : R3 × R3 => (fourierChar (-⟪p.2, p.1⟫_ℝ) : ℂ)) :=
      continuous_subtype_val.comp
       (continuous_fourierChar.comp ((continuous_snd.inner continuous_fst).neg))
     exact hc_f1.smul (((hm_cont n).comp continuous_fst).mul hc_f2)
    have heq : (uncurry fun ξ y : R3 =>
      fourierChar ⟪x, ξ⟫_ℝ • (m n ξ * (fourierChar (-⟪y, ξ⟫_ℝ) • f y))) =
      fun p : R3 × R3 => (fourierChar ⟪x, p.1⟫_ℝ • (m n p.1 * (fourierChar (-⟪p.2, p.1⟫_ℝ) : ℂ))) * f p.2 := by
     ext ⟨ξ, y⟩; simp [uncurry, Circle.smul_def, mul_assoc]
    rw [heq]
    exact hc1.aestronglyMeasurable.mul (hf1.aestronglyMeasurable.comp_snd)
   have hdom : Integrable (uncurry fun ξ y : R3 => ‖m n ξ‖ * ‖f y‖) (volume.prod volume) :=
    (hm_int n).norm.mul_prod hf1.norm
   refine hdom.mono' hm_meas (of_forall fun ⟨ξ, y⟩ => ?_)
   simp [uncurry, Circle.smul_def, norm_fourierChar_coe]
  have hfinv_eq : 𝓕⁻ (g n) x = ∫ y, 𝓕 (m n) (y - x) * f y := by
   rw [Real.fourierInv_eq]
   have hinner : ∀ ξ, fourierChar ⟪ξ, x⟫_ℝ • g n ξ =
     ∫ y, fourierChar ⟪x, ξ⟫_ℝ • (m n ξ * (fourierChar (-⟪y, ξ⟫_ℝ) • f y)) := fun ξ => by
    dsimp only [g]
    rw [real_inner_comm ξ x, Real.fourier_eq, Circle.smul_def, smul_eq_mul,
     ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (of_forall fun y => ?_)
    simp only [Circle.smul_def, smul_eq_mul]
   simp_rw [hinner]
   rw [integral_integral_swap hprod_int]
   refine integral_congr_ae (of_forall fun y => ?_)
   dsimp only
   rw [Real.fourier_eq, ← integral_mul_const]
   refine integral_congr_ae (of_forall fun ξ => ?_)
   simp only [Circle.smul_def, smul_eq_mul]
   have hchar : (fourierChar ⟪x, ξ⟫_ℝ : ℂ) * (fourierChar (-⟪y, ξ⟫_ℝ) : ℂ) =
     (fourierChar (-⟪ξ, y - x⟫_ℝ) : ℂ) := by
    rw [Real.fourierChar_apply, Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_add]
    congr 1
    rw [inner_sub_right, real_inner_comm ξ y, real_inner_comm ξ x]
    push_cast; ring
   calc (fourierChar ⟪x, ξ⟫_ℝ : ℂ) * (m n ξ * ((fourierChar (-⟪y, ξ⟫_ℝ) : ℂ) * f y))
     = ((fourierChar ⟪x, ξ⟫_ℝ : ℂ) * (fourierChar (-⟪y, ξ⟫_ℝ) : ℂ)) * m n ξ * f y := by ring
    _ = (fourierChar (-⟪ξ, y - x⟫_ℝ) : ℂ) * m n ξ * f y := by rw [hchar]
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
    rw [hnorm_cpow, norm_div, norm_real, norm_of_nonneg pi_pos.le]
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
     refine integral_mono_of_nonneg (of_forall fun _ => norm_nonneg _)
      (hf1.norm.const_mul _) (of_forall fun y => ?_)
     dsimp only; rw [norm_mul]
     exact mul_le_mul_of_nonneg_right (hker_bdd (y - x)) (norm_nonneg _)
   _ = (4 * π * |t|) ^ (-(3 / 2 : ℝ)) * ∫ y, ‖f y‖ := integral_const_mul _ _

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
     rw [← ofReal_norm, ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      rpow_two]
    rw [Lp.norm_def, ← toReal_pow, h2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
   rw [hsq_eq]
   have hint_sq : Integrable (fun ξ => ‖(m n ξ - schrodMult t ξ) * 𝓕 f ξ‖ ^ 2) volume :=
    hmem_sub.norm.integrable_sq
   rw [← ofReal_integral_eq_lintegral_ofReal hint_sq (of_forall fun _ => sq_nonneg _),
    toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
  have hsq_tendsto : Tendsto (fun n : ℕ => ∫ ξ, ‖(m n ξ - schrodMult t ξ) * 𝓕 f ξ‖ ^ 2) atTop (𝓝 0) := by
   have hdom : Integrable (fun ξ => 4 * ‖𝓕 f ξ‖ ^ 2) volume := hFf_L2.norm.integrable_sq.const_mul 4
   have h0 : (0 : ℝ) = ∫ _ξ : R3, (0 : ℝ) := by simp
   rw [h0]
   refine tendsto_integral_of_dominated_convergence (fun ξ => 4 * ‖𝓕 f ξ‖ ^ 2) ?_ hdom ?_ ?_
   ·intro n
    exact (((hm_cont n).sub (continuous_schrodMult t)).mul hFf_cont).norm.pow 2 |>.aestronglyMeasurable
   ·intro n
    exact of_forall fun ξ => by
     rw [norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
     have hle : ‖m n ξ - schrodMult t ξ‖ ≤ 2 := by
      calc ‖m n ξ - schrodMult t ξ‖ ≤ ‖m n ξ‖ + ‖schrodMult t ξ‖ := norm_sub_le _ _
       _ ≤ 1 + 1 := add_le_add (hm_norm_le n ξ) (norm_schrodMult t ξ).le
       _ = 2 := by norm_num
     have hsq : ‖m n ξ - schrodMult t ξ‖ ^ 2 ≤ 4 := by
      nlinarith [norm_nonneg (m n ξ - schrodMult t ξ)]
     exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
   ·refine of_forall fun ξ => ?_
    have hm_lim : Tendsto (fun n : ℕ => m n ξ) atTop (𝓝 (schrodMult t ξ)) := by
     have hexp_lim : Tendsto (fun n : ℕ => -(b n) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) atTop
       (𝓝 ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I)) := by
      have h1n : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
       tendsto_one_div_add_atTop_nhds_zero_nat
      have h1n_c : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) :=
       (continuous_ofReal.tendsto 0).comp h1n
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

  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun n => ?_
  dsimp only [Function.comp_apply]
  rw [← hnorm_sq n, Real.sqrt_sq (norm_nonneg _)]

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
  rw [Lp.norm_def, ofReal_toReal (Lp.eLpNorm_ne_top _)]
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

section R3ProdAndGauss
noncomputable def equivR3Prod : R3 ≃ᵐ ℝ × ℝ × ℝ :=
 (((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
  ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow (α := ℝ))))

lemma measurePreserving_equivR3Prod :
  MeasurePreserving equivR3Prod (volume : Measure R3)
   ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
 unfold equivR3Prod
 refine MeasurePreserving.trans ?_ ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ))
 exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
  (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)

lemma equivR3Prod_symm_apply (a b c : ℝ) :
  equivR3Prod.symm (a, b, c) = WithLp.toLp 2 ![a, b, c] := by
 ext i
 fin_cases i <;> rfl

lemma gauss_1d_inv_rpow_integrable :
    Integrable (fun u : ℝ => Real.exp (-(2 * u ^ 2)) * |u| ^ (-(2 / 3 : ℝ))) volume ∧
    ∫ u : ℝ, Real.exp (-(2 * u ^ 2)) * |u| ^ (-(2 / 3 : ℝ)) ≤ 8 := by
  let g : ℝ → ℝ := fun u => Real.exp (-(2 * u ^ 2)) * |u| ^ (-(2 / 3 : ℝ))
  have hg_nn : ∀ u : ℝ, 0 ≤ g u := fun u => by dsimp only [g]; positivity
  have hg_meas : AEStronglyMeasurable g volume := by
    have hm1 : Measurable (fun u : ℝ => Real.exp (-(2 * u ^ 2))) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)).neg).measurable
    have hm2 : Measurable (fun u : ℝ => |u| ^ (-(2 / 3 : ℝ))) :=
      continuous_abs.measurable.pow_const _
    exact (hm1.mul hm2).aestronglyMeasurable
  have hg_even : ∀ u : ℝ, g (-u) = g u := fun u => by dsimp only [g]; simp [abs_neg]
  have hint_01 : IntegrableOn (fun u : ℝ => u ^ (-(2 / 3 : ℝ))) (Ioc 0 1) volume := by
    have hi : IntervalIntegrable (fun u : ℝ => u ^ (-(2 / 3 : ℝ))) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    exact hi.1
  have hval_01 : ∫ u in Ioc (0 : ℝ) 1, u ^ (-(2 / 3 : ℝ)) = 3 := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(2 / 3)))]
    norm_num
  have hint_1inf : IntegrableOn (fun u : ℝ => u ^ (-(2 : ℝ))) (Ioi 1) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  have hval_1inf : ∫ u in Ioi (1 : ℝ), u ^ (-(2 : ℝ)) = 1 := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
    norm_num
  have hg_01 : IntegrableOn g (Ioc 0 1) volume ∧ ∫ u in Ioc (0 : ℝ) 1, g u ≤ 3 := by
    have hdom : ∀ u ∈ Ioc (0 : ℝ) 1, g u ≤ u ^ (-(2 / 3 : ℝ)) := fun u hu => by
      have hu_pos : 0 < u := hu.1
      dsimp only [g]
      rw [abs_of_pos hu_pos]
      have hexp : Real.exp (-(2 * u ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
      calc Real.exp (-(2 * u ^ 2)) * u ^ (-(2 / 3 : ℝ)) ≤ 1 * u ^ (-(2 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hu_pos.le _)
        _ = u ^ (-(2 / 3 : ℝ)) := one_mul _
    have hint : IntegrableOn g (Ioc 0 1) volume :=
      hint_01.mono' hg_meas.restrict ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Eventually.of_forall fun u hu => by rw [Real.norm_of_nonneg (hg_nn u)]; exact hdom u hu))
    exact ⟨hint, (setIntegral_mono_on hint hint_01 measurableSet_Ioc hdom).trans_eq hval_01⟩
  have hg_1inf : IntegrableOn g (Ioi 1) volume ∧ ∫ u in Ioi (1 : ℝ), g u ≤ 1 := by
    have hdom : ∀ u ∈ Ioi (1 : ℝ), g u ≤ u ^ (-(2 : ℝ)) := fun u hu => by
      have hu_pos : 0 < u := by linarith [mem_Ioi.mp hu]
      have hu1 : 1 ≤ u := le_of_lt (mem_Ioi.mp hu)
      dsimp only [g]
      rw [abs_of_pos hu_pos]
      have hpow1 : u ^ (-(2 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu1 (by norm_num)
      have hexp : Real.exp (-(2 * u ^ 2)) ≤ u ^ (-(2 : ℝ)) := by
        rw [Real.exp_neg, Real.rpow_neg hu_pos.le, Real.rpow_two]
        have h1 : u ^ 2 ≤ Real.exp (2 * u ^ 2) := by
          have := Real.add_one_le_exp (2 * u ^ 2); nlinarith [sq_nonneg u]
        exact inv_anti₀ (by positivity) h1
      calc Real.exp (-(2 * u ^ 2)) * u ^ (-(2 / 3 : ℝ)) ≤ Real.exp (-(2 * u ^ 2)) * 1 :=
            mul_le_mul_of_nonneg_left hpow1 (by positivity)
        _ = Real.exp (-(2 * u ^ 2)) := mul_one _
        _ ≤ u ^ (-(2 : ℝ)) := hexp
    have hint : IntegrableOn g (Ioi 1) volume :=
      hint_1inf.mono' hg_meas.restrict ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Eventually.of_forall fun u hu => by rw [Real.norm_of_nonneg (hg_nn u)]; exact hdom u hu))
    exact ⟨hint, (setIntegral_mono_on hint hint_1inf measurableSet_Ioi hdom).trans_eq hval_1inf⟩
  have hIoi_eq : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi (1 : ℝ)) := Ioc_disjoint_Ioi_same
  have hg_pos : IntegrableOn g (Ioi 0) volume ∧ ∫ u in Ioi (0 : ℝ), g u ≤ 4 := by
    rw [hIoi_eq]
    refine ⟨hg_01.1.union hg_1inf.1, ?_⟩
    rw [setIntegral_union hdisj measurableSet_Ioi hg_01.1 hg_1inf.1]
    linarith [hg_01.2, hg_1inf.2]
  have hg_neg : IntegrableOn g (Iio 0) volume ∧ ∫ u in Iio (0 : ℝ), g u = ∫ u in Ioi (0 : ℝ), g u := by
    have hneg_set : -Ioi (0 : ℝ) = Iio (0 : ℝ) := by
      ext u; change 0 < -u ↔ u < 0; constructor <;> intro h <;> linarith
    have hint : IntegrableOn g (Iio 0) volume := by
      have h1 := hg_pos.1.comp_neg
      have hcomp : (fun u : ℝ => g (-u)) = g := funext hg_even
      rwa [hcomp, hneg_set] at h1
    have heq : ∫ u in Iio (0 : ℝ), g u = ∫ u in Ioi (0 : ℝ), g u := by
      have h1 := integral_comp_neg_Ioi (f := g) (c := (0 : ℝ))
      simp only [neg_zero, hg_even] at h1
      rw [integral_Iic_eq_integral_Iio] at h1
      exact h1.symm
    exact ⟨hint, heq⟩
  have hsplit : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ)) = ({0} : Set ℝ)ᶜ := by
    ext u; simp only [mem_union, mem_Iio, mem_Ioi, mem_compl_iff, mem_singleton_iff, ne_iff_lt_or_gt]
  have hae_compl : (({0} : Set ℝ)ᶜ : Set ℝ) =ᵐ[volume] univ :=
    ae_eq_univ.mpr (by rw [compl_compl]; exact measure_singleton 0)
  have hint_all : Integrable g volume := by
    have h1 : IntegrableOn g (({0} : Set ℝ)ᶜ) volume := by
      rw [← hsplit]; exact hg_neg.1.union hg_pos.1
    exact integrableOn_univ.mp (h1.congr_set_ae hae_compl.symm)
  refine ⟨hint_all, ?_⟩
  have hcompl_eq : ∫ u : ℝ, g u = ∫ u in ({0} : Set ℝ)ᶜ, g u :=
    setIntegral_univ.symm.trans (setIntegral_congr_set hae_compl).symm
  have hdisj2 : Disjoint (Iio (0 : ℝ)) (Ioi (0 : ℝ)) :=
    Set.disjoint_left.mpr fun u hu1 hu2 => by linarith [mem_Iio.mp hu1, mem_Ioi.mp hu2]
  rw [hcompl_eq, ← hsplit, setIntegral_union hdisj2 measurableSet_Ioi hg_neg.1 hg_pos.1, hg_neg.2]
  linarith [hg_pos.2]

lemma gauss_3d_inv_norm_sq_bound {M : ℝ} (hM : 0 < M) :
    Integrable (fun ξ : R3 => Real.exp (-(2 * ‖ξ‖ ^ 2 / M ^ 2)) * (‖ξ‖ ^ 2)⁻¹) volume ∧
    ∫ ξ : R3, Real.exp (-(2 * ‖ξ‖ ^ 2 / M ^ 2)) * (‖ξ‖ ^ 2)⁻¹ ≤ 172 * M := by
  let g1 : ℝ → ℝ := fun u => Real.exp (-(2 * u ^ 2)) * |u| ^ (-(2 / 3 : ℝ))
  let h1 : ℝ → ℝ := fun t => Real.exp (-(2 * t ^ 2 / M ^ 2)) * |t| ^ (-(2 / 3 : ℝ))
  obtain ⟨hg1_int, hg1_le⟩ := gauss_1d_inv_rpow_integrable
  have hh1_eq : ∀ t : ℝ, h1 t = M ^ (-(2 / 3 : ℝ)) * g1 (M⁻¹ * t) := fun t => by
    dsimp only [h1, g1]
    have hsq : 2 * (M⁻¹ * t) ^ 2 = 2 * t ^ 2 / M ^ 2 := by field_simp [hM.ne']
    have habs : |M⁻¹ * t| ^ (-(2 / 3 : ℝ)) = M ^ (2 / 3 : ℝ) * |t| ^ (-(2 / 3 : ℝ)) := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hM), Real.mul_rpow (inv_pos.mpr hM).le (abs_nonneg t),
        Real.inv_rpow hM.le, ← Real.rpow_neg hM.le, neg_neg]
    rw [hsq, habs]
    have hmul : M ^ (-(2 / 3 : ℝ)) * M ^ (2 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add hM, neg_add_cancel, Real.rpow_zero]
    calc Real.exp (-(2 * t ^ 2 / M ^ 2)) * |t| ^ (-(2 / 3 : ℝ))
        = (M ^ (-(2 / 3 : ℝ)) * M ^ (2 / 3 : ℝ)) * (Real.exp (-(2 * t ^ 2 / M ^ 2)) * |t| ^ (-(2 / 3 : ℝ))) := by
            rw [hmul, one_mul]
      _ = M ^ (-(2 / 3 : ℝ)) * (Real.exp (-(2 * t ^ 2 / M ^ 2)) * (M ^ (2 / 3 : ℝ) * |t| ^ (-(2 / 3 : ℝ)))) := by ring
  have hh1_int : Integrable h1 volume := by
    have hcomp : Integrable (fun t : ℝ => g1 (M⁻¹ * t)) volume :=
      hg1_int.comp_mul_left' (inv_ne_zero hM.ne')
    exact (hcomp.const_mul (M ^ (-(2 / 3 : ℝ)))).congr (Eventually.of_forall fun t => (hh1_eq t).symm)
  have hh1_val : ∫ t : ℝ, h1 t ≤ 8 * M ^ (1 / 3 : ℝ) := by
    have hfun : h1 = fun t => M ^ (-(2 / 3 : ℝ)) * g1 (M⁻¹ • t) := by
      ext t; rw [hh1_eq t, smul_eq_mul]
    rw [hfun, integral_const_mul,
      Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure ℝ)) (f := g1) M⁻¹ (hR := by positivity),
      Module.finrank_self, pow_one, inv_inv, smul_eq_mul]
    have hMpow : M ^ (-(2 / 3 : ℝ)) * M = M ^ (1 / 3 : ℝ) := by
      calc M ^ (-(2 / 3 : ℝ)) * M = M ^ (-(2 / 3 : ℝ)) * M ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = M ^ (-(2 / 3 : ℝ) + 1) := (Real.rpow_add hM _ _).symm
        _ = M ^ (1 / 3 : ℝ) := by norm_num
    calc M ^ (-(2 / 3 : ℝ)) * (M * ∫ u : ℝ, g1 u)
        = M ^ (1 / 3 : ℝ) * ∫ u : ℝ, g1 u := by rw [← mul_assoc, hMpow]
      _ ≤ M ^ (1 / 3 : ℝ) * 8 := mul_le_mul_of_nonneg_left hg1_le (by positivity)
      _ = 8 * M ^ (1 / 3 : ℝ) := by ring
  have hh1_nn : ∀ t : ℝ, 0 ≤ h1 t := fun t => by dsimp only [h1]; positivity
  have hr3_eval : ∀ ξ : R3, equivR3Prod ξ = (ξ 0, (ξ 1, ξ 2)) := fun ξ => by
    have hξ : equivR3Prod.symm (ξ 0, (ξ 1, ξ 2)) = ξ := by
      rw [equivR3Prod_symm_apply]; ext i; fin_cases i <;> rfl
    rw [← hξ]; exact equivR3Prod.apply_symm_apply _
  let H3 : R3 → ℝ := fun ξ => (1 / 3 : ℝ) * (h1 (ξ 0) * h1 (ξ 1) * h1 (ξ 2))
  let Fprod : ℝ × (ℝ × ℝ) → ℝ := fun p => (1 / 3 : ℝ) * (h1 p.1 * (h1 p.2.1 * h1 p.2.2))
  have hH3_eq_comp : H3 = Fprod ∘ equivR3Prod := by
    ext ξ; dsimp only [H3, Fprod, Function.comp_apply]; rw [hr3_eval ξ]; ring
  have hH3_prod : Integrable Fprod ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume)) :=
    (hh1_int.mul_prod (hh1_int.mul_prod hh1_int)).const_mul _
  have hH3_int : Integrable H3 volume := by
    rw [hH3_eq_comp]
    exact (measurePreserving_equivR3Prod.integrable_comp_emb equivR3Prod.measurableEmbedding).mpr hH3_prod
  have hH3_val : ∫ ξ : R3, H3 ξ ≤ 172 * M := by
    have heq : ∫ ξ : R3, H3 ξ =
        ∫ p : ℝ × (ℝ × ℝ), Fprod p ∂((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume)) := by
      rw [hH3_eq_comp]
      exact measurePreserving_equivR3Prod.integral_comp equivR3Prod.measurableEmbedding Fprod
    rw [heq]
    dsimp only [Fprod]
    rw [integral_const_mul, integral_prod_mul (f := h1) (g := fun q : ℝ × ℝ => h1 q.1 * h1 q.2),
      integral_prod_mul (f := h1) (g := h1)]
    have hnn : 0 ≤ ∫ t : ℝ, h1 t := integral_nonneg hh1_nn
    have hcube : (∫ t : ℝ, h1 t) * ((∫ t : ℝ, h1 t) * ∫ t : ℝ, h1 t) ≤ (8 * M ^ (1 / 3 : ℝ)) ^ 3 := by
      rw [show (∫ t : ℝ, h1 t) * ((∫ t : ℝ, h1 t) * ∫ t : ℝ, h1 t) = (∫ t : ℝ, h1 t) ^ 3 by ring]
      exact pow_le_pow_left₀ hnn hh1_val 3
    have hM3 : (8 * M ^ (1 / 3 : ℝ)) ^ 3 = 512 * M := by
      rw [mul_pow, ← Real.rpow_natCast (M ^ (1 / 3 : ℝ)), ← Real.rpow_mul hM.le]
      norm_num
    linarith
  have hae_nz : ∀ᵐ ξ : R3 ∂volume, ξ 0 ≠ 0 ∧ ξ 1 ≠ 0 ∧ ξ 2 ≠ 0 := by
    have hplane : ∀ j : Fin 3, volume {ξ : R3 | ξ j = 0} = 0 := fun j => by
      have hpre : equivR3Prod ⁻¹'
          (match j with
            | ⟨0, _⟩ => ({0} : Set ℝ) ×ˢ (univ ×ˢ univ)
            | ⟨1, _⟩ => univ ×ˢ (({0} : Set ℝ) ×ˢ univ)
            | ⟨2, _⟩ => univ ×ˢ (univ ×ˢ ({0} : Set ℝ))) = {ξ : R3 | ξ j = 0} := by
        fin_cases j <;> (ext ξ; simp only [mem_preimage, hr3_eval, mem_prod, mem_singleton_iff, mem_univ,
          mem_setOf_eq, and_true, true_and]; rfl)
      rw [← hpre]
      fin_cases j
      · rw [measurePreserving_equivR3Prod.measure_preimage
          ((measurableSet_singleton 0).prod (MeasurableSet.univ.prod MeasurableSet.univ)).nullMeasurableSet]
        simp [Measure.prod_prod]
      · rw [measurePreserving_equivR3Prod.measure_preimage
          (MeasurableSet.univ.prod ((measurableSet_singleton 0).prod MeasurableSet.univ)).nullMeasurableSet]
        simp [Measure.prod_prod]
      · rw [measurePreserving_equivR3Prod.measure_preimage
          (MeasurableSet.univ.prod (MeasurableSet.univ.prod (measurableSet_singleton 0))).nullMeasurableSet]
        simp [Measure.prod_prod]
    have h0 : ∀ᵐ ξ : R3 ∂volume, ξ 0 ≠ 0 := by
      rw [ae_iff]; simpa only [Classical.not_not] using hplane 0
    have h1 : ∀ᵐ ξ : R3 ∂volume, ξ 1 ≠ 0 := by
      rw [ae_iff]; simpa only [Classical.not_not] using hplane 1
    have h2 : ∀ᵐ ξ : R3 ∂volume, ξ 2 ≠ 0 := by
      rw [ae_iff]; simpa only [Classical.not_not] using hplane 2
    filter_upwards [h0, h1, h2] with ξ hξ0 hξ1 hξ2 using ⟨hξ0, hξ1, hξ2⟩
  have hdom_ae : ∀ᵐ ξ : R3 ∂volume, Real.exp (-(2 * ‖ξ‖ ^ 2 / M ^ 2)) * (‖ξ‖ ^ 2)⁻¹ ≤ H3 ξ := by
    filter_upwards [hae_nz] with ξ ⟨h0, h1, h2⟩
    have hnorm_eq : ‖ξ‖ ^ 2 = (ξ 0) ^ 2 + (ξ 1) ^ 2 + (ξ 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
    have ha : 0 < |ξ 0| := abs_pos.mpr h0
    have hb : 0 < |ξ 1| := abs_pos.mpr h1
    have hc : 0 < |ξ 2| := abs_pos.mpr h2
    set A : ℝ := |ξ 0| ^ (2 / 3 : ℝ)
    set B : ℝ := |ξ 1| ^ (2 / 3 : ℝ)
    set C : ℝ := |ξ 2| ^ (2 / 3 : ℝ)
    have hA_pos : 0 < A := Real.rpow_pos_of_pos ha _
    have hB_pos : 0 < B := Real.rpow_pos_of_pos hb _
    have hC_pos : 0 < C := Real.rpow_pos_of_pos hc _
    have hA3 : A ^ 3 = (ξ 0) ^ 2 := by
      dsimp only [A]; rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num
    have hB3 : B ^ 3 = (ξ 1) ^ 2 := by
      dsimp only [B]; rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]; norm_num
    have hC3 : C ^ 3 = (ξ 2) ^ 2 := by
      dsimp only [C]; rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num
    have hamgm : 3 * (A * B * C) ≤ ‖ξ‖ ^ 2 := by
      rw [hnorm_eq, ← hA3, ← hB3, ← hC3]
      nlinarith [sq_nonneg (A - B), sq_nonneg (B - C), sq_nonneg (C - A),
        mul_nonneg (by linarith : 0 ≤ A + B + C) (by positivity : 0 ≤ (A - B) ^ 2 + (B - C) ^ 2 + (C - A) ^ 2)]
    have hinv : (‖ξ‖ ^ 2)⁻¹ ≤ (1 / 3 : ℝ) * (|ξ 0| ^ (-(2 / 3 : ℝ)) * |ξ 1| ^ (-(2 / 3 : ℝ)) * |ξ 2| ^ (-(2 / 3 : ℝ))) := by
      have h1 : (‖ξ‖ ^ 2)⁻¹ ≤ (3 * (A * B * C))⁻¹ := inv_anti₀ (by positivity) hamgm
      refine h1.trans_eq ?_
      rw [mul_inv, mul_inv, mul_inv, one_div]
      dsimp only [A, B, C]
      rw [← Real.rpow_neg ha.le, ← Real.rpow_neg hb.le, ← Real.rpow_neg hc.le]
    have hexp : Real.exp (-(2 * ‖ξ‖ ^ 2 / M ^ 2)) =
        Real.exp (-(2 * (ξ 0) ^ 2 / M ^ 2)) * Real.exp (-(2 * (ξ 1) ^ 2 / M ^ 2)) *
          Real.exp (-(2 * (ξ 2) ^ 2 / M ^ 2)) := by
      rw [← Real.exp_add, ← Real.exp_add, hnorm_eq]; congr 1; ring
    dsimp only [H3, h1]
    rw [hexp]
    have hmul := mul_le_mul_of_nonneg_left hinv (by positivity :
      0 ≤ Real.exp (-(2 * (ξ 0) ^ 2 / M ^ 2)) * Real.exp (-(2 * (ξ 1) ^ 2 / M ^ 2)) *
        Real.exp (-(2 * (ξ 2) ^ 2 / M ^ 2)))
    linarith
  have hmeas : AEStronglyMeasurable (fun ξ : R3 => Real.exp (-(2 * ‖ξ‖ ^ 2 / M ^ 2)) * (‖ξ‖ ^ 2)⁻¹) volume := by
    have hm1 : Measurable (fun ξ : R3 => Real.exp (-(2 * ‖ξ‖ ^ 2 / M ^ 2))) :=
      (Real.continuous_exp.comp (((continuous_const.mul (continuous_norm.pow 2)).div_const _).neg)).measurable
    have hm2 : Measurable (fun ξ : R3 => (‖ξ‖ ^ 2)⁻¹) := (continuous_norm.pow 2).measurable.inv
    exact (hm1.mul hm2).aestronglyMeasurable
  have hint : Integrable (fun ξ : R3 => Real.exp (-(2 * ‖ξ‖ ^ 2 / M ^ 2)) * (‖ξ‖ ^ 2)⁻¹) volume :=
    hH3_int.mono' hmeas (by
      filter_upwards [hdom_ae] with ξ hξ
      rw [Real.norm_of_nonneg (by positivity)]; exact hξ)
  exact ⟨hint, (integral_mono_ae hint hH3_int hdom_ae).trans hH3_val⟩

end R3ProdAndGauss

section FourierHelpers
lemma finrank_R3_lp : Module.finrank ℝ R3 = 3 := by
  simp [R3, finrank_euclideanSpace_fin]

lemma norm_add_pow6_le (a b : ℂ) : ‖a + b‖ ^ 6 ≤ 32 * ‖a‖ ^ 6 + 32 * ‖b‖ ^ 6 := by
  have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have h2 : ‖a + b‖ ^ 6 ≤ (‖a‖ + ‖b‖) ^ 6 := pow_le_pow_left₀ (norm_nonneg _) h1 6
  have h3 : (‖a‖ + ‖b‖) ^ 6 ≤ 32 * ‖a‖ ^ 6 + 32 * ‖b‖ ^ 6 := by
    have h4 : (‖a‖ + ‖b‖) ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    have h5 : (‖a‖ + ‖b‖) ^ 6 ≤ (2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)) ^ 3 := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) h4 3
    have h6 : (‖a‖ ^ 2 + ‖b‖ ^ 2) ^ 3 ≤ 4 * (‖a‖ ^ 6 + ‖b‖ ^ 6) := by
      have ha : 0 ≤ ‖a‖ ^ 2 := sq_nonneg _
      have hb : 0 ≤ ‖b‖ ^ 2 := sq_nonneg _
      nlinarith [sq_nonneg (‖a‖ ^ 2 - ‖b‖ ^ 2), mul_nonneg (add_nonneg ha hb) (sq_nonneg (‖a‖ ^ 2 - ‖b‖ ^ 2))]
    nlinarith
  exact h2.trans h3

lemma norm_add_pow2_le (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have h2 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

lemma norm_add_pow10_le_lp (a b : ℂ) : ‖a + b‖ ^ 10 ≤ 2 ^ 10 * ‖a‖ ^ 10 + 2 ^ 10 * ‖b‖ ^ 10 := by
  have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have h2 : ‖a + b‖ ≤ 2 * max ‖a‖ ‖b‖ := by linarith [le_max_left ‖a‖ ‖b‖, le_max_right ‖a‖ ‖b‖]
  have h3 : ‖a + b‖ ^ 10 ≤ (2 * max ‖a‖ ‖b‖) ^ 10 := pow_le_pow_left₀ (norm_nonneg _) h2 10
  rw [mul_pow] at h3
  have h4 : (max ‖a‖ ‖b‖) ^ 10 ≤ ‖a‖ ^ 10 + ‖b‖ ^ 10 := by
    rcases le_total ‖a‖ ‖b‖ with h | h
    · rw [max_eq_right h]; linarith [pow_nonneg (norm_nonneg a) 10]
    · rw [max_eq_left h]; linarith [pow_nonneg (norm_nonneg b) 10]
  nlinarith

lemma schwartz_translate (φ : SchwartzMap R3 ℂ) (x₀ : R3) :
    ∃ ψ : SchwartzMap R3 ℂ, ∀ y : R3, (ψ : R3 → ℂ) y = φ (y - x₀) := by
  have hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : R3 => φ (y - x₀)) :=
    φ.smooth'.comp (contDiff_id.sub contDiff_const)
  have hdec : ∀ k n : ℕ, ∃ C : ℝ, ∀ y : R3, ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (fun z : R3 => φ (z - x₀)) y‖ ≤ C := by
    intro k n
    obtain ⟨C1, hC1⟩ := φ.decay' k n
    obtain ⟨C2, hC2⟩ := φ.decay' 0 n
    have hC1_nn : 0 ≤ C1 := le_trans (by positivity) (hC1 0)
    have hC2_nn : 0 ≤ C2 := le_trans (by positivity) (hC2 0)
    refine ⟨(2 : ℝ) ^ k * C1 + (2 : ℝ) ^ k * ‖x₀‖ ^ k * C2, fun y => ?_⟩
    have hder : iteratedFDeriv ℝ n (fun z : R3 => φ (z - x₀)) y = iteratedFDeriv ℝ n (φ : R3 → ℂ) (y - x₀) :=
      iteratedFDeriv_comp_sub n x₀ y
    rw [hder]
    have hy : ‖y‖ ≤ 2 * max ‖y - x₀‖ ‖x₀‖ := by
      have htri : ‖y‖ ≤ ‖y - x₀‖ + ‖x₀‖ := by simpa [sub_add_cancel] using norm_add_le (y - x₀) x₀
      linarith [le_max_left ‖y - x₀‖ ‖x₀‖, le_max_right ‖y - x₀‖ ‖x₀‖]
    have hyk : ‖y‖ ^ k ≤ (2 : ℝ) ^ k * ‖y - x₀‖ ^ k + (2 : ℝ) ^ k * ‖x₀‖ ^ k := by
      have h1 : ‖y‖ ^ k ≤ (2 * max ‖y - x₀‖ ‖x₀‖) ^ k := pow_le_pow_left₀ (norm_nonneg _) hy k
      rw [mul_pow] at h1
      have h2 : (max ‖y - x₀‖ ‖x₀‖) ^ k ≤ ‖y - x₀‖ ^ k + ‖x₀‖ ^ k := by
        rcases le_total ‖y - x₀‖ ‖x₀‖ with h | h
        · rw [max_eq_right h]; linarith [pow_nonneg (norm_nonneg (y - x₀)) k]
        · rw [max_eq_left h]; linarith [pow_nonneg (norm_nonneg x₀) k]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
    have hb1 : ‖y - x₀‖ ^ k * ‖iteratedFDeriv ℝ n (φ : R3 → ℂ) (y - x₀)‖ ≤ C1 := hC1 (y - x₀)
    have hb2 : ‖iteratedFDeriv ℝ n (φ : R3 → ℂ) (y - x₀)‖ ≤ C2 := by
      have h : ‖y - x₀‖ ^ 0 * ‖iteratedFDeriv ℝ n (φ : R3 → ℂ) (y - x₀)‖ ≤ C2 := hC2 (y - x₀)
      simpa only [pow_zero, one_mul] using h
    calc ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (φ : R3 → ℂ) (y - x₀)‖
        ≤ ((2 : ℝ) ^ k * ‖y - x₀‖ ^ k + (2 : ℝ) ^ k * ‖x₀‖ ^ k) * ‖iteratedFDeriv ℝ n (φ : R3 → ℂ) (y - x₀)‖ :=
          mul_le_mul_of_nonneg_right hyk (norm_nonneg _)
      _ = (2 : ℝ) ^ k * (‖y - x₀‖ ^ k * ‖iteratedFDeriv ℝ n (φ : R3 → ℂ) (y - x₀)‖) +
          (2 : ℝ) ^ k * ‖x₀‖ ^ k * ‖iteratedFDeriv ℝ n (φ : R3 → ℂ) (y - x₀)‖ := by ring
      _ ≤ (2 : ℝ) ^ k * C1 + (2 : ℝ) ^ k * ‖x₀‖ ^ k * C2 :=
          add_le_add (mul_le_mul_of_nonneg_left hb1 (by positivity))
            (mul_le_mul_of_nonneg_left hb2 (by positivity))
  exact ⟨⟨fun y => φ (y - x₀), hcd, hdec⟩, fun _ => rfl⟩

lemma schwartz_rescale_translate (φ : SchwartzMap R3 ℂ) {lam : ℝ} (hlam : 0 < lam) (x : R3) :
    ∃ ψ : SchwartzMap R3 ℂ, ∀ y : R3, (ψ : R3 → ℂ) y = ((Real.sqrt lam : ℝ) : ℂ) * φ (lam • (y - x)) := by
  obtain ⟨φ₁, hφ₁⟩ := schwartz_translate φ (lam • x)
  let e : R3 ≃L[ℝ] R3 :=
    { toLinearEquiv := LinearEquiv.smulOfNeZero ℝ R3 lam hlam.ne'
      continuous_toFun := continuous_const.smul continuous_id
      continuous_invFun := continuous_const.smul continuous_id }
  let φ₂ : SchwartzMap R3 ℂ := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e φ₁
  refine ⟨((Real.sqrt lam : ℝ) : ℂ) • φ₂, fun y => ?_⟩
  change ((Real.sqrt lam : ℝ) : ℂ) * φ₁ (lam • y) = _
  rw [hφ₁ (lam • y), smul_sub]

lemma U_zero_eq_self (ψ : SchwartzMap R3 ℂ) (y : R3) :
    FourierTransform.fourierInv (fun ξ =>
      Complex.exp ((-(4 * Real.pi ^ 2 * (0 : ℝ) * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
        FourierTransform.fourier (ψ : R3 → ℂ) ξ) y = ψ y := by
  have hfun : (fun ξ : R3 =>
      Complex.exp ((-(4 * Real.pi ^ 2 * (0 : ℝ) * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
        FourierTransform.fourier (ψ : R3 → ℂ) ξ) =
      (FourierTransform.fourier ψ : SchwartzMap R3 ℂ) := by
    ext ξ
    simp only [mul_zero, zero_mul, neg_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul]
    exact (congrFun (SchwartzMap.fourier_coe ψ) ξ).symm
  rw [hfun, ← congrFun (SchwartzMap.fourierInv_coe (FourierTransform.fourier ψ)) y,
    FourierPair.fourierInv_fourier_eq ψ]

lemma fourier_rescale_translate (φ φ_sc : SchwartzMap R3 ℂ) {lam : ℝ} (hlam : 0 < lam) (x : R3)
    (hφ_sc : ∀ y : R3, (φ_sc : R3 → ℂ) y = ((Real.sqrt lam : ℝ) : ℂ) * φ (lam • (y - x))) (ξ : R3) :
    FourierTransform.fourier (φ_sc : R3 → ℂ) ξ =
      ((Real.sqrt lam * lam⁻¹ ^ 3 : ℝ) : ℂ) *
        (Real.fourierChar (-inner ℝ x ξ) • FourierTransform.fourier (φ : R3 → ℂ) (lam⁻¹ • ξ)) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  have hshift := integral_add_right_eq_self (μ := (volume : Measure R3))
    (fun y : R3 => Real.fourierChar (-inner ℝ y ξ) • (φ_sc : R3 → ℂ) y) x
  rw [← hshift]
  have h1 : ∀ y : R3, Real.fourierChar (-inner ℝ (y + x) ξ) • (φ_sc : R3 → ℂ) (y + x) =
      (((Real.sqrt lam : ℝ) : ℂ) * (Real.fourierChar (-inner ℝ x ξ) : ℂ)) *
        (Real.fourierChar (-inner ℝ (lam • y) (lam⁻¹ • ξ)) • (φ : R3 → ℂ) (lam • y)) := fun y => by
    rw [hφ_sc (y + x), add_sub_cancel_right]
    have hin1 : -inner ℝ (y + x) ξ = (-inner ℝ x ξ) + (-inner ℝ y ξ) := by
      rw [inner_add_left]; ring
    have hin2 : inner ℝ (lam • y) (lam⁻¹ • ξ) = inner ℝ y ξ := by
      rw [inner_smul_left, inner_smul_right]; simp only [conj_trivial]
      rw [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]
    rw [hin1, hin2, AddChar.map_add_eq_mul]
    simp only [Circle.smul_def, smul_eq_mul, Circle.coe_mul]
    ring
  simp_rw [h1, integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure R3))
    (f := fun z : R3 => Real.fourierChar (-inner ℝ z (lam⁻¹ • ξ)) • (φ : R3 → ℂ) z)
    lam (hR := hlam.le), finrank_R3_lp]
  simp only [Circle.smul_def, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_inv, inv_pow]
  ring

lemma plancherel_kinetic_le_energy_lp (w : SchwartzMap R3 ℂ) :
    ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2 ≤ NLSCritical.energy (w : R3 → ℂ) := by
  let Fw : SchwartzMap R3 ℂ := FourierTransform.fourier w
  have hF_eq : ∀ ξ : R3, FourierTransform.fourier (w : R3 → ℂ) ξ = Fw ξ := fun ξ =>
    (congrFun (SchwartzMap.fourier_coe w) ξ).symm
  have hint_norm2 : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2) volume := by
    obtain ⟨C, hC⟩ := Fw.decay' 0 0
    refine ((Fw.integrable_pow_mul volume 2).const_mul C).mono'
      (by simp_rw [hF_eq]; exact ((continuous_norm.pow 2).mul (Fw.continuous.norm.pow 2)).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (by positivity), hF_eq]
    have hb : ‖(Fw : R3 → ℂ) ξ‖ ≤ C := by
      have hξ := hC ξ; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hξ; exact hξ
    calc ‖ξ‖ ^ 2 * ‖(Fw : R3 → ℂ) ξ‖ ^ 2 = (‖ξ‖ ^ 2 * ‖(Fw : R3 → ℂ) ξ‖) * ‖(Fw : R3 → ℂ) ξ‖ := by ring
      _ ≤ (‖ξ‖ ^ 2 * ‖(Fw : R3 → ℂ) ξ‖) * C := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = C * (‖ξ‖ ^ 2 * ‖(Fw : R3 → ℂ) ξ‖) := by ring
  have hint_j : ∀ j : Fin 3, Integrable (fun ξ : R3 => (ξ j) ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2) volume := fun j => by
    refine hint_norm2.mono'
      (by simp_rw [hF_eq]; exact (((PiLp.continuous_apply 2 _ j).pow 2).mul (Fw.continuous.norm.pow 2)).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : |ξ j| ≤ ‖ξ‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
    have hle : (ξ j) ^ 2 ≤ ‖ξ‖ ^ 2 := by nlinarith [sq_abs (ξ j), abs_nonneg (ξ j), norm_nonneg ξ]
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have hterm : ∀ j : Fin 3,
      ∫ x : R3, ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2 =
        (4 * Real.pi ^ 2) * ∫ ξ : R3, (ξ j) ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2 := fun j => by
    let djw : SchwartzMap R3 ℂ := SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ w)
    have hl2 : ∫ x : R3, ‖(djw : R3 → ℂ) x‖ ^ 2 = ∫ ξ : R3, ‖FourierTransform.fourier (djw : R3 → ℂ) ξ‖ ^ 2 := by
      have hsq : ∀ φ : SchwartzMap R3 ℂ, ∫ x : R3, ‖(φ : R3 → ℂ) x‖ ^ 2 = ‖φ.toLp 2 volume‖ ^ 2 := fun φ => by
        have hmem := φ.memLp 2 volume
        have hnorm : ‖φ.toLp 2 volume‖ = (eLpNorm (φ : R3 → ℂ) 2 volume).toReal := by
          have hcoe : (φ.toLp 2 volume : R3 → ℂ) =ᵐ[volume] (φ : R3 → ℂ) := hmem.coeFn_toLp
          rw [Lp.norm_def, eLpNorm_congr_ae hcoe]
        rw [hnorm, eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
        simp only [ENNReal.toReal_ofNat, one_div]
        rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
        norm_num
        have hint : Integrable (fun x : R3 => ‖(φ : R3 → ℂ) x‖ ^ 2) volume := by
          simpa [Real.rpow_two] using hmem.integrable_norm_rpow (by norm_num) (by norm_num)
        rw [integral_eq_lintegral_of_nonneg_ae (of_forall fun _ => sq_nonneg _) hint.aestronglyMeasurable]
        congr 1; refine lintegral_congr fun x => ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
      have hF : (fun ξ : R3 => ‖FourierTransform.fourier (djw : R3 → ℂ) ξ‖ ^ 2) =
          fun ξ => ‖((FourierTransform.fourier djw : SchwartzMap R3 ℂ) : R3 → ℂ) ξ‖ ^ 2 := by
        ext ξ; exact congrArg (fun z => ‖z‖ ^ 2) (congrFun (SchwartzMap.fourier_coe djw) ξ).symm
      rw [hF, hsq (FourierTransform.fourier djw), hsq djw, ← SchwartzMap.toLp_fourier_eq djw]
      change ‖djw.toLp 2 volume‖ ^ 2 = ‖Lp.fourierTransformₗᵢ R3 ℂ (djw.toLp 2 volume)‖ ^ 2
      rw [(Lp.fourierTransformₗᵢ R3 ℂ).norm_map]
    change ∫ x : R3, ‖(djw : R3 → ℂ) x‖ ^ 2 = _
    rw [hl2]
    have hF_dj : ∀ ξ : R3, FourierTransform.fourier (djw : R3 → ℂ) ξ =
        (2 * Real.pi * Complex.I * (ξ j : ℂ)) * FourierTransform.fourier (w : R3 → ℂ) ξ := fun ξ => by
      have hline : LineDeriv.lineDerivOp (single j (1 : ℝ)) w = djw := rfl
      have h := congr_arg (fun f : SchwartzMap R3 ℂ => f ξ) (SchwartzMap.fourier_lineDerivOp_eq w (single j (1 : ℝ)))
      rw [hline] at h
      have h1 : (FourierTransform.fourier djw : SchwartzMap R3 ℂ) ξ = FourierTransform.fourier (djw : R3 → ℂ) ξ :=
        congrFun (SchwartzMap.fourier_coe djw) ξ
      have h2 : (inner ℝ ξ (single j (1 : ℝ)) : ℝ) = ξ j := by rw [EuclideanSpace.inner_single_right]; simp
      have htemp : Function.HasTemperateGrowth (fun y : R3 => inner ℝ y (single j (1 : ℝ))) :=
        ((innerSL ℝ).flip (single j (1 : ℝ))).hasTemperateGrowth
      rw [← h1, h]
      simp only [SchwartzMap.smul_apply, smul_eq_mul]
      rw [SchwartzMap.smulLeftCLM_apply_apply htemp, h2, congrFun (SchwartzMap.fourier_coe w) ξ, Complex.real_smul]
      ring
    have hfun : (fun ξ : R3 => ‖FourierTransform.fourier (djw : R3 → ℂ) ξ‖ ^ 2) =
        fun ξ => (4 * Real.pi ^ 2) * ((ξ j) ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2) := by
      ext ξ; rw [hF_dj ξ, norm_mul, mul_pow, norm_mul, norm_mul, norm_mul]
      simp only [Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
      have hsq : |ξ j| ^ 2 = (ξ j) ^ 2 := sq_abs _
      calc (2 * Real.pi * |ξ j|) ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2
          = (4 * Real.pi ^ 2) * (|ξ j| ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2) := by ring
        _ = (4 * Real.pi ^ 2) * ((ξ j) ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2) := by rw [hsq]
    rw [hfun, integral_const_mul]
  have hkin : ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2 =
      (4 * Real.pi ^ 2) * ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2 := by
    have hsum : ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2 =
        ∑ j : Fin 3, (4 * Real.pi ^ 2) * ∫ ξ : R3, (ξ j) ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ => hterm j
    rw [hsum, ← Finset.mul_sum]; congr 1
    rw [← integral_finset_sum Finset.univ (fun j _ => hint_j j)]; congr 1; ext ξ
    rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]
    congr 1; refine Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]
  have hdj_int : ∀ j : Fin 3, Integrable (fun x : R3 => ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2) volume := fun j =>
    ((SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ w)).memLp 2 volume).norm.integrable_sq
  have hE_int : Integrable (fun x : R3 => (1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2) +
      (1 / 6 : ℝ) * ‖(w : R3 → ℂ) x‖ ^ 6) volume :=
    ((integrable_finset_sum Finset.univ fun j _ => hdj_int j).const_mul _).add
      (((w.memLp 6 volume).integrable_norm_pow (by norm_num)).const_mul _)
  have hgrad_le : (1 / 2 : ℝ) * ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2 ≤
      NLSCritical.energy (w : R3 → ℂ) := by
    rw [← integral_finset_sum Finset.univ fun j _ => hdj_int j, ← integral_const_mul]
    exact integral_mono ((integrable_finset_sum Finset.univ fun j _ => hdj_int j).const_mul _) hE_int
      fun x => by linarith [show (0 : ℝ) ≤ (1 / 6 : ℝ) * ‖(w : R3 → ℂ) x‖ ^ 6 by positivity]
  have hK_nn : 0 ≤ ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2 :=
    integral_nonneg fun _ => by positivity
  have hpi : (2 : ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  nlinarith

lemma energy_density_integrable (φ : SchwartzMap R3 ℂ) :
    Integrable (fun y : R3 => (1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (φ : R3 → ℂ) y (single j 1)‖ ^ 2) +
      (1 / 6 : ℝ) * ‖(φ : R3 → ℂ) y‖ ^ 6) volume :=
  ((integrable_finset_sum Finset.univ fun j _ =>
    ((SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ φ)).memLp 2 volume).norm.integrable_sq).const_mul _).add
    (((φ.memLp 6 volume).integrable_norm_pow (by norm_num)).const_mul _)

lemma freq_kin_integrable (φ : SchwartzMap R3 ℂ) :
    Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (φ : R3 → ℂ) ξ‖ ^ 2) volume := by
  let Fφ : SchwartzMap R3 ℂ := FourierTransform.fourier φ
  have hF_eq : ∀ ξ : R3, FourierTransform.fourier (φ : R3 → ℂ) ξ = Fφ ξ := fun ξ =>
    (congrFun (SchwartzMap.fourier_coe φ) ξ).symm
  obtain ⟨C, hC⟩ := Fφ.decay' 0 0
  refine ((Fφ.integrable_pow_mul volume 2).const_mul C).mono'
    (by simp_rw [hF_eq]; exact ((continuous_norm.pow 2).mul (Fφ.continuous.norm.pow 2)).aestronglyMeasurable)
    (of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (by positivity), hF_eq]
  have hb : ‖(Fφ : R3 → ℂ) ξ‖ ≤ C := by
    have hξ := hC ξ; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hξ; exact hξ
  calc ‖ξ‖ ^ 2 * ‖(Fφ : R3 → ℂ) ξ‖ ^ 2 = (‖ξ‖ ^ 2 * ‖(Fφ : R3 → ℂ) ξ‖) * ‖(Fφ : R3 → ℂ) ξ‖ := by ring
    _ ≤ (‖ξ‖ ^ 2 * ‖(Fφ : R3 → ℂ) ξ‖) * C := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = C * (‖ξ‖ ^ 2 * ‖(Fφ : R3 → ℂ) ξ‖) := by ring

end FourierHelpers

-- =========================================================================
-- Section: Keraani.R1.H2 (Frame Orthogonality, Weak-Zero Preservation, and
--          Multiprofile Energy Decoupling)
-- =========================================================================

section KeraaniH2Proof

open FourierTransform

noncomputable def Ufree (t : ℝ) (g : R3 → ℂ) : R3 → ℂ :=
  FourierTransform.fourierInv (fun ξ =>
    Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
      FourierTransform.fourier g ξ)

noncomputable def h1Inner (f g : SchwartzMap R3 ℂ) : ℝ :=
  ∫ ξ : R3, ‖ξ‖ ^ 2 *
    (FourierTransform.fourier (f : R3 → ℂ) ξ * star (FourierTransform.fourier (g : R3 → ℂ) ξ)).re

noncomputable def h1NormSq (f : SchwartzMap R3 ℂ) : ℝ :=
  ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ ^ 2

noncomputable def W0Int (r : SchwartzMap R3 ℂ) (lam : ℝ) (x : R3) (τ : ℝ) (χ : SchwartzMap R3 ℂ) : ℝ :=
  ∫ ξ : R3, ‖ξ‖ ^ 2 *
    (Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
      FourierTransform.fourier (r : R3 → ℂ) ξ *
      star (FourierTransform.fourier (fun z => ((Real.sqrt lam : ℝ) : ℂ) * χ (lam • (z - x))) ξ)).re

def W0Seq (r : ℕ → SchwartzMap R3 ℂ) (lam : ℕ → ℝ) (x : ℕ → R3) (τ : ℕ → ℝ) : Prop :=
  ∀ χ : SchwartzMap R3 ℂ, Tendsto (fun n => W0Int (r n) (lam n) (x n) (τ n) χ) atTop (𝓝 0)

def OrthPair (lam lam' : ℕ → ℝ) (x x' : ℕ → R3) (τ τ' : ℕ → ℝ) : Prop :=
  ∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀,
    M ≤ lam n / lam' n + lam' n / lam n +
      lam n * lam' n * |τ n - τ' n| + Real.sqrt (lam n * lam' n) * ‖x n - x' n‖


lemma contDiff_const_smul_R3 (c : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun η : R3 => c • η) :=
  (c • ContinuousLinearMap.id ℝ R3).contDiff.of_le le_top

lemma fourier_schwartz_add (f g : SchwartzMap R3 ℂ) (ξ : R3) :
    FourierTransform.fourier ((f + g : SchwartzMap R3 ℂ) : R3 → ℂ) ξ =
      FourierTransform.fourier (f : R3 → ℂ) ξ + FourierTransform.fourier (g : R3 → ℂ) ξ := by
  rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
  have hf : Integrable (fun x : R3 => Real.fourierChar (-inner ℝ x ξ) • (f : R3 → ℂ) x) volume :=
    f.integrable.norm.mono'
      (((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg).smul f.continuous).aestronglyMeasurable)
      (of_forall fun x => by rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul])
  have hg : Integrable (fun x : R3 => Real.fourierChar (-inner ℝ x ξ) • (g : R3 → ℂ) x) volume :=
    g.integrable.norm.mono'
      (((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg).smul g.continuous).aestronglyMeasurable)
      (of_forall fun x => by rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul])
  have hpt : (fun x : R3 => Real.fourierChar (-inner ℝ x ξ) • ((f + g : SchwartzMap R3 ℂ) : R3 → ℂ) x) =
      fun x => Real.fourierChar (-inner ℝ x ξ) • (f : R3 → ℂ) x + Real.fourierChar (-inner ℝ x ξ) • (g : R3 → ℂ) x := by
    ext x; change Real.fourierChar (-inner ℝ x ξ) • ((f : R3 → ℂ) x + (g : R3 → ℂ) x) = _; rw [smul_add]
  rw [hpt, integral_add hf hg]

lemma fourier_schwartz_neg (g : SchwartzMap R3 ℂ) (ξ : R3) :
    FourierTransform.fourier ((-g : SchwartzMap R3 ℂ) : R3 → ℂ) ξ =
      -FourierTransform.fourier (g : R3 → ℂ) ξ := by
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_neg]
  refine integral_congr_ae (of_forall fun x => ?_)
  change Real.fourierChar (-inner ℝ x ξ) • (-(g : R3 → ℂ) x) = _; rw [smul_neg]

lemma fourier_schwartz_sub (f g : SchwartzMap R3 ℂ) (ξ : R3) :
    FourierTransform.fourier ((f - g : SchwartzMap R3 ℂ) : R3 → ℂ) ξ =
      FourierTransform.fourier (f : R3 → ℂ) ξ - FourierTransform.fourier (g : R3 → ℂ) ξ := by
  rw [sub_eq_add_neg, fourier_schwartz_add, fourier_schwartz_neg, ← sub_eq_add_neg]

lemma fourier_schwartz_smul (c : ℂ) (g : SchwartzMap R3 ℂ) (ξ : R3) :
    FourierTransform.fourier ((c • g : SchwartzMap R3 ℂ) : R3 → ℂ) ξ =
      c * FourierTransform.fourier (g : R3 → ℂ) ξ := by
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
  refine integral_congr_ae (of_forall fun x => ?_)
  change Real.fourierChar (-inner ℝ x ξ) • (c * (g : R3 → ℂ) x) = _
  simp only [Circle.smul_def, smul_eq_mul]; ring

lemma fourier_schwartz_zero (ξ : R3) :
    FourierTransform.fourier ((0 : SchwartzMap R3 ℂ) : R3 → ℂ) ξ = 0 := by
  rw [Real.fourier_eq]; simp

-- Elementary algebraic inequalities

lemma amgm_pow6_51 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) :
    a * b ^ 5 ≤ (c⁻¹ ^ 30 / 6) * a ^ 6 + (5 * c ^ 6 / 6) * b ^ 6 := by
  set u : ℝ := c⁻¹ ^ 5 * a
  set v : ℝ := c * b
  have hu : 0 ≤ u := by dsimp only [u]; positivity
  have hv : 0 ≤ v := by dsimp only [v]; positivity
  have hpoly : 0 ≤ (u - v) ^ 2 * (u ^ 4 + 2 * u ^ 3 * v + 3 * u ^ 2 * v ^ 2 + 4 * u * v ^ 3 + 5 * v ^ 4) := by
    positivity
  have hid : u ^ 6 + 5 * v ^ 6 - 6 * (u * v ^ 5) =
      (u - v) ^ 2 * (u ^ 4 + 2 * u ^ 3 * v + 3 * u ^ 2 * v ^ 2 + 4 * u * v ^ 3 + 5 * v ^ 4) := by ring
  have huv : u * v ^ 5 = a * b ^ 5 := by
    dsimp only [u, v]
    have hinv : c⁻¹ ^ 5 * c ^ 5 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hc.ne', one_pow]
    calc c⁻¹ ^ 5 * a * (c * b) ^ 5 = (c⁻¹ ^ 5 * c ^ 5) * (a * b ^ 5) := by ring
      _ = a * b ^ 5 := by rw [hinv, one_mul]
  have hu6 : u ^ 6 = c⁻¹ ^ 30 * a ^ 6 := by dsimp only [u]; ring
  have hv6 : v ^ 6 = c ^ 6 * b ^ 6 := by dsimp only [v]; ring
  linarith only [hpoly, hid, huv, hu6, hv6]

lemma amgm_pow5_26 {b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c) :
    b ^ 5 ≤ (c⁻¹ ^ 12 / 4) * b ^ 2 + (3 * c ^ 4 / 4) * b ^ 6 := by
  set t : ℝ := Real.sqrt b
  have ht : 0 ≤ t := Real.sqrt_nonneg b
  have htsq : t ^ 2 = b := Real.sq_sqrt hb
  set u : ℝ := c⁻¹ ^ 3 * t
  set v : ℝ := c * t ^ 3
  have hu : 0 ≤ u := by dsimp only [u]; positivity
  have hv : 0 ≤ v := by dsimp only [v]; positivity
  have hpoly : 0 ≤ (u - v) ^ 2 * (u ^ 2 + 2 * u * v + 3 * v ^ 2) := by positivity
  have hid : u ^ 4 + 3 * v ^ 4 - 4 * (u * v ^ 3) =
      (u - v) ^ 2 * (u ^ 2 + 2 * u * v + 3 * v ^ 2) := by ring
  have huv : u * v ^ 3 = b ^ 5 := by
    dsimp only [u, v]
    have hinv : c⁻¹ ^ 3 * c ^ 3 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hc.ne', one_pow]
    calc c⁻¹ ^ 3 * t * (c * t ^ 3) ^ 3 = (c⁻¹ ^ 3 * c ^ 3) * (t ^ 2) ^ 5 := by ring
      _ = b ^ 5 := by rw [hinv, one_mul, htsq]
  have hu4 : u ^ 4 = c⁻¹ ^ 12 * b ^ 2 := by
    dsimp only [u]
    calc (c⁻¹ ^ 3 * t) ^ 4 = c⁻¹ ^ 12 * (t ^ 2) ^ 2 := by ring
      _ = c⁻¹ ^ 12 * b ^ 2 := by rw [htsq]
  have hv4 : v ^ 4 = c ^ 4 * b ^ 6 := by
    dsimp only [v]
    calc (c * t ^ 3) ^ 4 = c ^ 4 * (t ^ 2) ^ 6 := by ring
      _ = c ^ 4 * b ^ 6 := by rw [htsq]
  linarith only [hpoly, hid, huv, hu4, hv4]

lemma add_pow6_cross_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 6 ≤ a ^ 6 + b ^ 6 + 62 * (a ^ 5 * b + a * b ^ 5) := by
  have h1 : (a + b) ^ 6 - a ^ 6 - b ^ 6 =
      6 * (a ^ 5 * b) + 15 * (a ^ 4 * b ^ 2) + 20 * (a ^ 3 * b ^ 3) + 15 * (a ^ 2 * b ^ 4) + 6 * (a * b ^ 5) := by ring
  rcases le_total a b with hab | hba
  · have h42 : a ^ 4 * b ^ 2 ≤ a * b ^ 5 := by
      have : a ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ ha hab 3
      have hmul := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ a * b ^ 2)
      linarith only [hmul]
    have h33 : a ^ 3 * b ^ 3 ≤ a * b ^ 5 := by
      have : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
      have hmul := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ a * b ^ 3)
      linarith only [hmul]
    have h24 : a ^ 2 * b ^ 4 ≤ a * b ^ 5 := by
      have hmul := mul_le_mul_of_nonneg_left hab (by positivity : 0 ≤ a * b ^ 4)
      linarith only [hmul]
    have hnn1 : 0 ≤ a ^ 5 * b := by positivity
    have hnn2 : 0 ≤ a * b ^ 5 := by positivity
    have hexp : 62 * (a ^ 5 * b + a * b ^ 5) = 62 * (a ^ 5 * b) + 62 * (a * b ^ 5) := by ring
    linarith only [h1, h42, h33, h24, hnn1, hnn2, hexp]
  · have h42 : a ^ 4 * b ^ 2 ≤ a ^ 5 * b := by
      have hmul := mul_le_mul_of_nonneg_left hba (by positivity : 0 ≤ a ^ 4 * b)
      linarith only [hmul]
    have h33 : a ^ 3 * b ^ 3 ≤ a ^ 5 * b := by
      have : b ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hb hba 2
      have hmul := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ a ^ 3 * b)
      linarith only [hmul]
    have h24 : a ^ 2 * b ^ 4 ≤ a ^ 5 * b := by
      have : b ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ hb hba 3
      have hmul := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ a ^ 2 * b)
      linarith only [hmul]
    have hnn1 : 0 ≤ a ^ 5 * b := by positivity
    have hnn2 : 0 ≤ a * b ^ 5 := by positivity
    have hexp : 62 * (a ^ 5 * b + a * b ^ 5) = 62 * (a ^ 5 * b) + 62 * (a * b ^ 5) := by ring
    linarith only [h1, h42, h33, h24, hnn1, hnn2, hexp]

lemma norm_add_pow6_cross_le (z w : ℂ) :
    ‖z + w‖ ^ 6 ≤ ‖z‖ ^ 6 + ‖w‖ ^ 6 + 62 * (‖z‖ ^ 5 * ‖w‖ + ‖z‖ * ‖w‖ ^ 5) := by
  calc ‖z + w‖ ^ 6 ≤ (‖z‖ + ‖w‖) ^ 6 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z w) 6
    _ ≤ ‖z‖ ^ 6 + ‖w‖ ^ 6 + 62 * (‖z‖ ^ 5 * ‖w‖ + ‖z‖ * ‖w‖ ^ 5) :=
        add_pow6_cross_le (norm_nonneg z) (norm_nonneg w)

lemma sq_le_of_amgm_kh2 {x A B : ℝ} (hx : 0 ≤ x) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ c > (0 : ℝ), x ≤ (1 / (2 * c)) * A + (c / 2) * B) :
    x ≤ Real.sqrt A * Real.sqrt B := by
  by_cases hB0 : B = 0
  · subst hB0; rw [Real.sqrt_zero, mul_zero]
    by_contra hlt; push Not at hlt
    have hc : 0 < (A + 1) / x := by positivity
    have h1 := h ((A + 1) / x) hc
    simp only [mul_zero, add_zero] at h1
    have h2 : 1 / (2 * ((A + 1) / x)) * A = (A / (2 * (A + 1))) * x := by field_simp [hlt.ne']
    rw [h2] at h1
    have hfrac : A / (2 * (A + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith
  · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    by_cases hA0 : A = 0
    · subst hA0; rw [Real.sqrt_zero, zero_mul]
      by_contra hlt; push Not at hlt
      have hc : 0 < x / B := by positivity
      have h1 := h (x / B) hc
      simp only [mul_zero, zero_add] at h1
      have h2 : x / B / 2 * B = x / 2 := by field_simp [hBpos.ne']
      rw [h2] at h1; linarith
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hc : 0 < Real.sqrt A / Real.sqrt B := by positivity
      have h1 := h (Real.sqrt A / Real.sqrt B) hc
      have hval : 1 / (2 * (Real.sqrt A / Real.sqrt B)) * A + (Real.sqrt A / Real.sqrt B) / 2 * B =
          Real.sqrt A * Real.sqrt B := by
        have hsA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hApos).ne'
        have hsB : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hBpos).ne'
        field_simp [hsA, hsB]
        rw [Real.sq_sqrt hA, Real.sq_sqrt hB]; ring
      linarith only [h1, hval]

-- Energy decomposition via Plancherel

lemma h1NormSq_nonneg (f : SchwartzMap R3 ℂ) : 0 ≤ h1NormSq f :=
  integral_nonneg fun _ => by positivity

lemma h1Inner_integrable (f g : SchwartzMap R3 ℂ) :
    Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 *
      (FourierTransform.fourier (f : R3 → ℂ) ξ * star (FourierTransform.fourier (g : R3 → ℂ) ξ)).re) volume := by
  have hf := freq_kin_integrable f
  have hg := freq_kin_integrable g
  have hF_f : ∀ ξ : R3, FourierTransform.fourier (f : R3 → ℂ) ξ = (FourierTransform.fourier f : SchwartzMap R3 ℂ) ξ :=
    fun ξ => (congrFun (SchwartzMap.fourier_coe f) ξ).symm
  have hF_g : ∀ ξ : R3, FourierTransform.fourier (g : R3 → ℂ) ξ = (FourierTransform.fourier g : SchwartzMap R3 ℂ) ξ :=
    fun ξ => (congrFun (SchwartzMap.fourier_coe g) ξ).symm
  have hmeas : AEStronglyMeasurable (fun ξ : R3 => ‖ξ‖ ^ 2 *
      (FourierTransform.fourier (f : R3 → ℂ) ξ * star (FourierTransform.fourier (g : R3 → ℂ) ξ)).re) volume := by
    simp_rw [hF_f, hF_g]
    exact ((continuous_norm.pow 2).mul (Complex.continuous_re.comp
      ((FourierTransform.fourier f).continuous.mul
        (Complex.continuous_conj.comp (FourierTransform.fourier g).continuous)))).aestronglyMeasurable
  refine ((hf.add hg).const_mul (1 / 2 : ℝ)).mono' hmeas (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hre : |(FourierTransform.fourier (f : R3 → ℂ) ξ * star (FourierTransform.fourier (g : R3 → ℂ) ξ)).re| ≤
      ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ := by
    calc |(FourierTransform.fourier (f : R3 → ℂ) ξ * star (FourierTransform.fourier (g : R3 → ℂ) ξ)).re|
        ≤ ‖FourierTransform.fourier (f : R3 → ℂ) ξ * star (FourierTransform.fourier (g : R3 → ℂ) ξ)‖ :=
          Complex.abs_re_le_norm _
      _ = ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ := by
          rw [norm_mul, norm_star]
  have hab : ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ≤
      (1 / 2 : ℝ) * (‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ ^ 2 + ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ^ 2) := by
    nlinarith [sq_nonneg (‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ - ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖)]
  have hmul := mul_le_mul_of_nonneg_left (hre.trans hab) (sq_nonneg ‖ξ‖)
  dsimp only [Pi.add_apply]
  linarith only [hmul]

lemma h1Inner_abs_le (f g : SchwartzMap R3 ℂ) :
    |h1Inner f g| ≤ Real.sqrt (h1NormSq f) * Real.sqrt (h1NormSq g) := by
  refine sq_le_of_amgm_kh2 (abs_nonneg _) (h1NormSq_nonneg f) (h1NormSq_nonneg g) fun c hc => ?_
  have hf := freq_kin_integrable f
  have hg := freq_kin_integrable g
  have h1 : |h1Inner f g| ≤ ∫ ξ : R3, ‖ξ‖ ^ 2 *
      (‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖) := by
    have hnorm := norm_integral_le_integral_norm (μ := volume) (fun ξ : R3 => ‖ξ‖ ^ 2 *
      (FourierTransform.fourier (f : R3 → ℂ) ξ * star (FourierTransform.fourier (g : R3 → ℂ) ξ)).re)
    rw [Real.norm_eq_abs] at hnorm
    refine hnorm.trans (integral_mono (h1Inner_integrable f g).norm ?_ fun ξ => ?_)
    · have hmeas : AEStronglyMeasurable (fun ξ : R3 => ‖ξ‖ ^ 2 *
          (‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖)) volume := by
        have hF_f : ∀ ξ : R3, FourierTransform.fourier (f : R3 → ℂ) ξ = (FourierTransform.fourier f : SchwartzMap R3 ℂ) ξ :=
          fun ξ => (congrFun (SchwartzMap.fourier_coe f) ξ).symm
        have hF_g : ∀ ξ : R3, FourierTransform.fourier (g : R3 → ℂ) ξ = (FourierTransform.fourier g : SchwartzMap R3 ℂ) ξ :=
          fun ξ => (congrFun (SchwartzMap.fourier_coe g) ξ).symm
        simp_rw [hF_f, hF_g]
        exact ((continuous_norm.pow 2).mul
          ((FourierTransform.fourier f).continuous.norm.mul (FourierTransform.fourier g).continuous.norm)).aestronglyMeasurable
      refine ((hf.add hg).const_mul (1 / 2 : ℝ)).mono' hmeas (Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      dsimp only [Pi.add_apply]
      have hab : ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ≤
          (1 / 2 : ℝ) * (‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ ^ 2 + ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ^ 2) := by
        nlinarith [sq_nonneg (‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ - ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖)]
      have hmul := mul_le_mul_of_nonneg_left hab (sq_nonneg ‖ξ‖)
      linarith only [hmul]
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      calc |(FourierTransform.fourier (f : R3 → ℂ) ξ * star (FourierTransform.fourier (g : R3 → ℂ) ξ)).re|
          ≤ ‖FourierTransform.fourier (f : R3 → ℂ) ξ * star (FourierTransform.fourier (g : R3 → ℂ) ξ)‖ :=
            Complex.abs_re_le_norm _
        _ = ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ := by
            rw [norm_mul, norm_star]
  have hint_rhs : Integrable (fun ξ : R3 =>
      (1 / (2 * c)) * (‖ξ‖ ^ 2 * ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ ^ 2) +
      (c / 2) * (‖ξ‖ ^ 2 * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ^ 2)) volume :=
    (hf.const_mul _).add (hg.const_mul _)
  have hint_mid : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 *
      (‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖)) volume := by
    have hF_f : ∀ ξ : R3, FourierTransform.fourier (f : R3 → ℂ) ξ = (FourierTransform.fourier f : SchwartzMap R3 ℂ) ξ :=
      fun ξ => (congrFun (SchwartzMap.fourier_coe f) ξ).symm
    have hF_g : ∀ ξ : R3, FourierTransform.fourier (g : R3 → ℂ) ξ = (FourierTransform.fourier g : SchwartzMap R3 ℂ) ξ :=
      fun ξ => (congrFun (SchwartzMap.fourier_coe g) ξ).symm
    refine ((hf.add hg).const_mul (1 / 2 : ℝ)).mono'
      (by simp_rw [hF_f, hF_g]; exact ((continuous_norm.pow 2).mul
        ((FourierTransform.fourier f).continuous.norm.mul (FourierTransform.fourier g).continuous.norm)).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    dsimp only [Pi.add_apply]
    have hab : ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ≤
        (1 / 2 : ℝ) * (‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ ^ 2 + ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ^ 2) := by
      nlinarith [sq_nonneg (‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ - ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖)]
    have hmul := mul_le_mul_of_nonneg_left hab (sq_nonneg ‖ξ‖)
    linarith only [hmul]
  refine h1.trans ?_
  have h2 := integral_mono hint_mid hint_rhs fun ξ => ?_
  · rw [integral_add (hf.const_mul _) (hg.const_mul _), integral_const_mul, integral_const_mul] at h2
    exact h2
  · have hq : 0 ≤ (‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ / Real.sqrt c -
        Real.sqrt c * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖) ^ 2 := sq_nonneg _
    have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    have hcsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
    have hident : (‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ / Real.sqrt c -
        Real.sqrt c * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖) ^ 2 =
        2 * ((1 / (2 * c)) * ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ ^ 2) -
        2 * (‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖) +
        2 * ((c / 2) * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ^ 2) := by
      field_simp [hsc, hc.ne']; rw [hcsq]; ring
    have hstep : ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ≤
        (1 / (2 * c)) * ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ ^ 2 +
        (c / 2) * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ^ 2 := by linarith only [hq, hident]
    have hmul := mul_le_mul_of_nonneg_left hstep (sq_nonneg ‖ξ‖)
    linarith only [hmul]

lemma plancherel_kinetic_exact (w : SchwartzMap R3 ℂ) :
    ∫ x : R3, (∑ j : Fin 3, ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2) =
      (4 * Real.pi ^ 2) * h1NormSq w := by
  let Fw : SchwartzMap R3 ℂ := FourierTransform.fourier w
  have hF_eq : ∀ ξ : R3, FourierTransform.fourier (w : R3 → ℂ) ξ = Fw ξ := fun ξ =>
    (congrFun (SchwartzMap.fourier_coe w) ξ).symm
  have hint_norm2 : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2) volume :=
    freq_kin_integrable w
  have hint_j : ∀ j : Fin 3, Integrable (fun ξ : R3 => (ξ j) ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2) volume := fun j => by
    refine hint_norm2.mono'
      (by simp_rw [hF_eq]; exact (((PiLp.continuous_apply 2 _ j).pow 2).mul (Fw.continuous.norm.pow 2)).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : |ξ j| ≤ ‖ξ‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
    have hle : (ξ j) ^ 2 ≤ ‖ξ‖ ^ 2 := by nlinarith [sq_abs (ξ j), abs_nonneg (ξ j), norm_nonneg ξ]
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have hdj_int : ∀ j : Fin 3, Integrable (fun x : R3 => ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2) volume := fun j =>
    ((SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ w)).memLp 2 volume).norm.integrable_sq
  have hterm : ∀ j : Fin 3,
      ∫ x : R3, ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2 =
        (4 * Real.pi ^ 2) * ∫ ξ : R3, (ξ j) ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2 := fun j => by
    let djw : SchwartzMap R3 ℂ := SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ w)
    have hl2 : ∫ x : R3, ‖(djw : R3 → ℂ) x‖ ^ 2 = ∫ ξ : R3, ‖FourierTransform.fourier (djw : R3 → ℂ) ξ‖ ^ 2 := by
      have hsq : ∀ φ : SchwartzMap R3 ℂ, ∫ x : R3, ‖(φ : R3 → ℂ) x‖ ^ 2 = ‖φ.toLp 2 volume‖ ^ 2 := fun φ => by
        have hmem := φ.memLp 2 volume
        have hnorm : ‖φ.toLp 2 volume‖ = (eLpNorm (φ : R3 → ℂ) 2 volume).toReal := by
          have hcoe : (φ.toLp 2 volume : R3 → ℂ) =ᵐ[volume] (φ : R3 → ℂ) := hmem.coeFn_toLp
          rw [Lp.norm_def, eLpNorm_congr_ae hcoe]
        rw [hnorm, eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
        simp only [ENNReal.toReal_ofNat, one_div]
        rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
        norm_num
        have hint : Integrable (fun x : R3 => ‖(φ : R3 → ℂ) x‖ ^ 2) volume := by
          simpa [Real.rpow_two] using hmem.integrable_norm_rpow (by norm_num) (by norm_num)
        rw [integral_eq_lintegral_of_nonneg_ae (of_forall fun _ => sq_nonneg _) hint.aestronglyMeasurable]
        congr 1; refine lintegral_congr fun x => ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
      have hF : (fun ξ : R3 => ‖FourierTransform.fourier (djw : R3 → ℂ) ξ‖ ^ 2) =
          fun ξ => ‖((FourierTransform.fourier djw : SchwartzMap R3 ℂ) : R3 → ℂ) ξ‖ ^ 2 := by
        ext ξ; exact congrArg (fun z => ‖z‖ ^ 2) (congrFun (SchwartzMap.fourier_coe djw) ξ).symm
      rw [hF, hsq (FourierTransform.fourier djw), hsq djw, ← SchwartzMap.toLp_fourier_eq djw]
      change ‖djw.toLp 2 volume‖ ^ 2 = ‖Lp.fourierTransformₗᵢ R3 ℂ (djw.toLp 2 volume)‖ ^ 2
      rw [(Lp.fourierTransformₗᵢ R3 ℂ).norm_map]
    change ∫ x : R3, ‖(djw : R3 → ℂ) x‖ ^ 2 = _
    rw [hl2]
    have hF_dj : ∀ ξ : R3, FourierTransform.fourier (djw : R3 → ℂ) ξ =
        (2 * Real.pi * Complex.I * (ξ j : ℂ)) * FourierTransform.fourier (w : R3 → ℂ) ξ := fun ξ => by
      have hline : LineDeriv.lineDerivOp (single j (1 : ℝ)) w = djw := rfl
      have h := congr_arg (fun f : SchwartzMap R3 ℂ => f ξ) (SchwartzMap.fourier_lineDerivOp_eq w (single j (1 : ℝ)))
      rw [hline] at h
      have h1 : (FourierTransform.fourier djw : SchwartzMap R3 ℂ) ξ = FourierTransform.fourier (djw : R3 → ℂ) ξ :=
        congrFun (SchwartzMap.fourier_coe djw) ξ
      have h2 : (inner ℝ ξ (single j (1 : ℝ)) : ℝ) = ξ j := by rw [EuclideanSpace.inner_single_right]; simp
      have htemp : Function.HasTemperateGrowth (fun y : R3 => inner ℝ y (single j (1 : ℝ))) :=
        ((innerSL ℝ).flip (single j (1 : ℝ))).hasTemperateGrowth
      rw [← h1, h]
      simp only [SchwartzMap.smul_apply, smul_eq_mul]
      rw [SchwartzMap.smulLeftCLM_apply_apply htemp, h2, congrFun (SchwartzMap.fourier_coe w) ξ, Complex.real_smul]
      ring
    have hfun : (fun ξ : R3 => ‖FourierTransform.fourier (djw : R3 → ℂ) ξ‖ ^ 2) =
        fun ξ => (4 * Real.pi ^ 2) * ((ξ j) ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2) := by
      ext ξ; rw [hF_dj ξ, norm_mul, mul_pow, norm_mul, norm_mul, norm_mul]
      simp only [Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
      have hsq : |ξ j| ^ 2 = (ξ j) ^ 2 := sq_abs _
      calc (2 * Real.pi * |ξ j|) ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2
          = (4 * Real.pi ^ 2) * (|ξ j| ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2) := by ring
        _ = (4 * Real.pi ^ 2) * ((ξ j) ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2) := by rw [hsq]
    rw [hfun, integral_const_mul]
  rw [integral_finset_sum Finset.univ fun j _ => hdj_int j]
  have hsum : ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2 =
      ∑ j : Fin 3, (4 * Real.pi ^ 2) * ∫ ξ : R3, (ξ j) ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ => hterm j
  rw [hsum, ← Finset.mul_sum]; congr 1
  rw [← integral_finset_sum Finset.univ (fun j _ => hint_j j)]; congr 1; ext ξ
  rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]
  congr 1; refine Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]

lemma energy_eq_h1_plus_L6 (w : SchwartzMap R3 ℂ) :
    NLSCritical.energy (w : R3 → ℂ) =
      2 * Real.pi ^ 2 * h1NormSq w + (1 / 6 : ℝ) * ∫ y : R3, ‖(w : R3 → ℂ) y‖ ^ 6 := by
  unfold NLSCritical.energy
  have hdj : ∀ j : Fin 3, Integrable (fun x : R3 => ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2) volume := fun j =>
    ((SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ w)).memLp 2 volume).norm.integrable_sq
  have hkin : Integrable (fun x : R3 => (1 / 2 : ℝ) * ∑ j : Fin 3, ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2) volume :=
    (integrable_finsetSum Finset.univ fun j _ => hdj j).const_mul _
  have hpot : Integrable (fun x : R3 => (1 / 6 : ℝ) * ‖(w : R3 → ℂ) x‖ ^ 6) volume :=
    ((w.memLp 6 volume).integrable_norm_pow (by norm_num)).const_mul _
  rw [integral_add hkin hpot, integral_const_mul, integral_const_mul, plancherel_kinetic_exact w]
  ring

lemma h1NormSq_add (f g : SchwartzMap R3 ℂ) :
    h1NormSq (f + g) = h1NormSq f + h1NormSq g + 2 * h1Inner f g := by
  have hF_add := fourier_schwartz_add f g
  have hpt : ∀ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier ((f + g : SchwartzMap R3 ℂ) : R3 → ℂ) ξ‖ ^ 2 =
      (‖ξ‖ ^ 2 * ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ ^ 2 +
        ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ^ 2) +
      2 * (‖ξ‖ ^ 2 * (FourierTransform.fourier (f : R3 → ℂ) ξ * star (FourierTransform.fourier (g : R3 → ℂ) ξ)).re) := fun ξ => by
    rw [hF_add ξ]
    have hnorm : ∀ a b : ℂ, ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (a * star b).re := fun a b => by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    rw [hnorm]; ring
  unfold h1NormSq h1Inner
  simp_rw [hpt]
  have hf := freq_kin_integrable f
  have hg := freq_kin_integrable g
  have hfg := h1Inner_integrable f g
  have hfg_sum : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ ^ 2 + ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ^ 2) volume := hf.add hg
  rw [integral_add hfg_sum (hfg.const_mul 2), integral_add hf hg, integral_const_mul]

lemma h1NormSq_sub (f g : SchwartzMap R3 ℂ) :
    h1NormSq (f - g) = h1NormSq f + h1NormSq g - 2 * h1Inner f g := by
  have hF_neg := fourier_schwartz_neg g
  have h1 := h1NormSq_add f (-g)
  rw [← sub_eq_add_neg] at h1
  have hng : h1NormSq (-g) = h1NormSq g := by
    unfold h1NormSq; refine integral_congr_ae (of_forall fun ξ => ?_); dsimp only; rw [hF_neg ξ, norm_neg]
  have hin : h1Inner f (-g) = -h1Inner f g := by
    unfold h1Inner
    have hpt : (fun ξ : R3 => ‖ξ‖ ^ 2 * (FourierTransform.fourier (f : R3 → ℂ) ξ *
        star (FourierTransform.fourier ((-g : SchwartzMap R3 ℂ) : R3 → ℂ) ξ)).re) =
        fun ξ => -(‖ξ‖ ^ 2 * (FourierTransform.fourier (f : R3 → ℂ) ξ *
          star (FourierTransform.fourier (g : R3 → ℂ) ξ)).re) := by
      ext ξ; rw [hF_neg ξ, star_neg, mul_neg, Complex.neg_re, mul_neg]
    rw [hpt, integral_neg]
  linarith only [h1, hng, hin]

lemma h1Inner_add_left (f₁ f₂ g : SchwartzMap R3 ℂ) :
    h1Inner (f₁ + f₂) g = h1Inner f₁ g + h1Inner f₂ g := by
  have hF := fourier_schwartz_add f₁ f₂
  unfold h1Inner
  have hpt : (fun ξ : R3 => ‖ξ‖ ^ 2 * (FourierTransform.fourier ((f₁ + f₂ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ *
      star (FourierTransform.fourier (g : R3 → ℂ) ξ)).re) =
      fun ξ => ‖ξ‖ ^ 2 * (FourierTransform.fourier (f₁ : R3 → ℂ) ξ * star (FourierTransform.fourier (g : R3 → ℂ) ξ)).re +
        ‖ξ‖ ^ 2 * (FourierTransform.fourier (f₂ : R3 → ℂ) ξ * star (FourierTransform.fourier (g : R3 → ℂ) ξ)).re := by
    ext ξ; rw [hF ξ, add_mul, Complex.add_re, mul_add]
  rw [hpt, integral_add (h1Inner_integrable f₁ g) (h1Inner_integrable f₂ g)]

lemma h1Inner_sub_left (f₁ f₂ g : SchwartzMap R3 ℂ) :
    h1Inner (f₁ - f₂) g = h1Inner f₁ g - h1Inner f₂ g := by
  have hF := fourier_schwartz_sub f₁ f₂
  unfold h1Inner
  have hpt : (fun ξ : R3 => ‖ξ‖ ^ 2 * (FourierTransform.fourier ((f₁ - f₂ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ *
      star (FourierTransform.fourier (g : R3 → ℂ) ξ)).re) =
      fun ξ => ‖ξ‖ ^ 2 * (FourierTransform.fourier (f₁ : R3 → ℂ) ξ * star (FourierTransform.fourier (g : R3 → ℂ) ξ)).re -
        ‖ξ‖ ^ 2 * (FourierTransform.fourier (f₂ : R3 → ℂ) ξ * star (FourierTransform.fourier (g : R3 → ℂ) ξ)).re := by
    ext ξ; rw [hF ξ, sub_mul, Complex.sub_re, mul_sub]
  rw [hpt, integral_sub (h1Inner_integrable f₁ g) (h1Inner_integrable f₂ g)]

lemma h1Inner_self (f : SchwartzMap R3 ℂ) : h1Inner f f = h1NormSq f := by
  unfold h1Inner h1NormSq
  refine integral_congr_ae (of_forall fun ξ => ?_)
  congr 1
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
  ring

lemma h1Inner_symm (f g : SchwartzMap R3 ℂ) : h1Inner f g = h1Inner g f := by
  unfold h1Inner
  refine integral_congr_ae (of_forall fun ξ => ?_)
  congr 1
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

-- Fourier transform of a linear profile ψ = U(-τ)(S_{lam, x} φ)

lemma fourier_profile_eq (φ ψ : SchwartzMap R3 ℂ) {lam : ℝ} (hlam : 0 < lam) (x : R3) (τ : ℝ)
    (hψ : ∀ y : R3, (ψ : R3 → ℂ) y =
      Ufree (-τ) (fun z => ((Real.sqrt lam : ℝ) : ℂ) * φ (lam • (z - x))) y) (ξ : R3) :
    FourierTransform.fourier (ψ : R3 → ℂ) ξ =
      schrodMult (-τ) ξ * ((Real.sqrt lam * lam⁻¹ ^ 3 : ℝ) : ℂ) *
        (Real.fourierChar (-inner ℝ x ξ) • FourierTransform.fourier (φ : R3 → ℂ) (lam⁻¹ • ξ)) := by
  obtain ⟨φ_sc, hφ_sc⟩ := schwartz_rescale_translate φ hlam x
  have hφ_eq : (fun z => ((Real.sqrt lam : ℝ) : ℂ) * φ (lam • (z - x))) = (φ_sc : R3 → ℂ) :=
    funext fun z => (hφ_sc z).symm
  let g : R3 → ℂ := fun η => schrodMult (-τ) η * FourierTransform.fourier (φ_sc : R3 → ℂ) η
  have hF_sc : ∀ η : R3, FourierTransform.fourier (φ_sc : R3 → ℂ) η =
      (FourierTransform.fourier φ_sc : SchwartzMap R3 ℂ) η := fun η =>
    (congrFun (SchwartzMap.fourier_coe φ_sc) η).symm
  have hg_cont : Continuous g := by
    dsimp only [g]; simp_rw [hF_sc]
    exact (continuous_schrodMult (-τ)).mul (FourierTransform.fourier φ_sc).continuous
  have hg1 : Integrable g volume := by
    refine (FourierTransform.fourier φ_sc).integrable.norm.mono' hg_cont.aestronglyMeasurable
      (of_forall fun η => ?_)
    dsimp only [g]; rw [norm_mul, norm_schrodMult, one_mul, hF_sc]
  have hg2 : MemLp g 2 volume := by
    refine ((FourierTransform.fourier φ_sc).memLp 2 volume).norm.mono' hg_cont.aestronglyMeasurable
      (of_forall fun η => ?_)
    dsimp only [g]; rw [norm_mul, norm_schrodMult, one_mul, hF_sc]
  have hψ_ae : (ψ : R3 → ℂ) =ᵐ[volume] (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : L2R3) : R3 → ℂ) := by
    filter_upwards [fourierInvL2_eq_ae_fourierInv hg1 hg2] with y hy
    rw [hy, hψ y, hφ_eq]; rfl
  have hψ_lp : ψ.toLp 2 volume = (Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) := by
    apply Lp.ext
    filter_upwards [(ψ.memLp 2 volume).coeFn_toLp, hψ_ae] with y h1 h2
    exact h1.trans h2
  have hF_lp : Lp.fourierTransformₗᵢ R3 ℂ (ψ.toLp 2 volume) = hg2.toLp g := by
    rw [hψ_lp, LinearIsometryEquiv.apply_symm_apply]
  -- Clean ae chain:
  have hF_ae' : FourierTransform.fourier (ψ : R3 → ℂ) =ᵐ[volume] g := by
    have hcoe1 : ((Lp.fourierTransformₗᵢ R3 ℂ (ψ.toLp 2 volume) : L2R3) : R3 → ℂ) =ᵐ[volume]
        FourierTransform.fourier (ψ : R3 → ℂ) := by
      have hsub := fourierL2_eq_ae_fourier ψ.integrable (ψ.memLp 2 volume)
      exact hsub
    have hcoe2 : ((Lp.fourierTransformₗᵢ R3 ℂ (ψ.toLp 2 volume) : L2R3) : R3 → ℂ) =ᵐ[volume] g := by
      rw [hF_lp]; exact hg2.coeFn_toLp
    exact hcoe1.symm.trans hcoe2
  have hF_cont : Continuous (FourierTransform.fourier (ψ : R3 → ℂ)) := by
    have h : FourierTransform.fourier (ψ : R3 → ℂ) = (FourierTransform.fourier ψ : SchwartzMap R3 ℂ) :=
      funext fun η => (congrFun (SchwartzMap.fourier_coe ψ) η).symm
    rw [h]; exact (FourierTransform.fourier ψ).continuous
  have heq_all : FourierTransform.fourier (ψ : R3 → ℂ) = g :=
    (hF_cont.ae_eq_iff_eq volume hg_cont).mp hF_ae'
  have hξ := congrFun heq_all ξ
  rw [hξ]; dsimp only [g]
  rw [fourier_rescale_translate φ φ_sc hlam x hφ_sc ξ]
  simp only [Circle.smul_def, smul_eq_mul]; ring

lemma h1NormSq_profile_eq (φ ψ : SchwartzMap R3 ℂ) {lam : ℝ} (hlam : 0 < lam) (x : R3) (τ : ℝ)
    (hψ : ∀ y : R3, (ψ : R3 → ℂ) y =
      Ufree (-τ) (fun z => ((Real.sqrt lam : ℝ) : ℂ) * φ (lam • (z - x))) y) :
    h1NormSq ψ = h1NormSq φ := by
  unfold h1NormSq
  have hpt : (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2) =
      fun ξ => (lam ^ (-3 : ℤ) : ℝ) * (‖lam⁻¹ • ξ‖ ^ 2 * ‖FourierTransform.fourier (φ : R3 → ℂ) (lam⁻¹ • ξ)‖ ^ 2) := by
    ext ξ
    rw [fourier_profile_eq φ ψ hlam x τ hψ ξ, norm_mul, norm_mul, norm_schrodMult, one_mul,
      Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam)]
    have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
    rw [zpow_neg, zpow_ofNat, mul_pow, mul_pow, mul_pow, hsq]
    field_simp [hlam.ne']
  rw [hpt, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure R3))
      (f := fun η : R3 => ‖η‖ ^ 2 * ‖FourierTransform.fourier (φ : R3 → ℂ) η‖ ^ 2)
      lam⁻¹ (hR := (inv_pos.mpr hlam).le),
    finrank_R3_lp, inv_pow, inv_inv, smul_eq_mul, zpow_neg, zpow_ofNat]
  field_simp [hlam.ne']

lemma h1NormSq_pos_of_energy_pos (φ ψ : SchwartzMap R3 ℂ) {lam : ℝ} (hlam : 0 < lam) (x : R3) (τ : ℝ)
    (hψ : ∀ y : R3, (ψ : R3 → ℂ) y =
      Ufree (-τ) (fun z => ((Real.sqrt lam : ℝ) : ℂ) * φ (lam • (z - x))) y)
    (hE : 0 < NLSCritical.energy (ψ : R3 → ℂ)) :
    0 < h1NormSq φ := by
  have hnn : 0 ≤ h1NormSq φ := h1NormSq_nonneg φ
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · exfalso
    have hψ0 : h1NormSq ψ = 0 := (h1NormSq_profile_eq φ ψ hlam x τ hψ).trans h0.symm
    have hF_eq : ∀ ξ : R3, FourierTransform.fourier (ψ : R3 → ℂ) ξ =
        (FourierTransform.fourier ψ : SchwartzMap R3 ℂ) ξ := fun ξ =>
      (congrFun (SchwartzMap.fourier_coe ψ) ξ).symm
    have hcont : Continuous (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2) := by
      simp_rw [hF_eq]; exact (continuous_norm.pow 2).mul ((FourierTransform.fourier ψ).continuous.norm.pow 2)
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ => by positivity) (freq_kin_integrable ψ)).mp hψ0
    have hall : ∀ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2 = 0 := fun ξ =>
      congrFun ((hcont.ae_eq_iff_eq volume continuous_const).mp hae) ξ
    have hF_zero : ∀ ξ : R3, FourierTransform.fourier (ψ : R3 → ℂ) ξ = 0 := by
      have hnz : ∀ ξ : R3, ξ ≠ 0 → FourierTransform.fourier (ψ : R3 → ℂ) ξ = 0 := fun ξ hξ => by
        have h1 := hall ξ
        have hn : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)
        have h2 : ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2 = 0 :=
          (mul_eq_zero.mp h1).resolve_left hn
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
      have hF_cont : Continuous (FourierTransform.fourier (ψ : R3 → ℂ)) := by
        rw [funext hF_eq]; exact (FourierTransform.fourier ψ).continuous
      intro ξ
      by_cases hξ : ξ = 0
      · subst hξ
        have hseq : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1)) : ℝ) • single (0 : Fin 3) (1 : ℝ)) atTop (𝓝 (0 : R3)) := by
          have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa using h1.smul_const (single (0 : Fin 3) (1 : ℝ))
        have hlim := (hF_cont.tendsto 0).comp hseq
        have hzero : ∀ n : ℕ, FourierTransform.fourier (ψ : R3 → ℂ) (((1 / ((n : ℝ) + 1)) : ℝ) • single (0 : Fin 3) (1 : ℝ)) = 0 := fun n => by
          apply hnz
          intro heq
          have h0c := congrArg (fun v : R3 => v 0) heq
          simp at h0c
          have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          linarith
        have hlim0 : Tendsto (fun n : ℕ => FourierTransform.fourier (ψ : R3 → ℂ) (((1 / ((n : ℝ) + 1)) : ℝ) • single (0 : Fin 3) (1 : ℝ))) atTop (𝓝 0) := by
          simp_rw [hzero]; exact tendsto_const_nhds
        exact tendsto_nhds_unique hlim hlim0
      · exact hnz ξ hξ
    have hψ_zero : ∀ y : R3, (ψ : R3 → ℂ) y = 0 := fun y => by
      have hinv := U_zero_eq_self ψ y
      rw [← hinv]
      simp only [neg_zero, mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul]
      have hf0 : FourierTransform.fourier (ψ : R3 → ℂ) = 0 := funext hF_zero
      rw [hf0, Real.fourierInv_eq]; simp
    have hE0 : NLSCritical.energy (ψ : R3 → ℂ) = 0 := by
      have hψ_eq0 : ψ = 0 := by ext y; exact hψ_zero y
      rw [hψ_eq0]
      rw [energy_eq_h1_plus_L6 0]
      have h0 : h1NormSq 0 = 0 := by
        unfold h1NormSq
        have hF0 : FourierTransform.fourier ((0 : SchwartzMap R3 ℂ) : R3 → ℂ) = 0 := by
          ext ξ; exact fourier_schwartz_zero ξ
        rw [hF0]; simp
      rw [h0]; simp
    linarith only [hE, hE0]
  · exact hpos

lemma W0Int_eq_h1Inner_profile (r φ ψ : SchwartzMap R3 ℂ) {lam : ℝ} (hlam : 0 < lam) (x : R3) (τ : ℝ)
    (hψ : ∀ y : R3, (ψ : R3 → ℂ) y =
      Ufree (-τ) (fun z => ((Real.sqrt lam : ℝ) : ℂ) * φ (lam • (z - x))) y) :
    W0Int r lam x τ φ = h1Inner r ψ := by
  obtain ⟨φ_sc, hφ_sc⟩ := schwartz_rescale_translate φ hlam x
  have hφ_eq : (fun z => ((Real.sqrt lam : ℝ) : ℂ) * φ (lam • (z - x))) = (φ_sc : R3 → ℂ) :=
    funext fun z => (hφ_sc z).symm
  unfold W0Int h1Inner
  refine integral_congr_ae (of_forall fun ξ => ?_)
  dsimp only; congr 1; congr 1
  rw [hφ_eq, fourier_profile_eq φ ψ hlam x τ hψ ξ, fourier_rescale_translate φ φ_sc hlam x hφ_sc ξ]
  have hstar : star (schrodMult (-τ) ξ) =
      Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) := by
    rw [Complex.star_def, conj_schrodMult (-τ) ξ]; unfold schrodMult; congr 1; push_cast; ring
  rw [star_mul, star_mul, star_mul, hstar]; ring

lemma W0Int_sub_left (r₁ r₂ : SchwartzMap R3 ℂ) (lam : ℝ) (x : R3) (τ : ℝ) (χ : SchwartzMap R3 ℂ) :
    W0Int (r₁ - r₂) lam x τ χ = W0Int r₁ lam x τ χ - W0Int r₂ lam x τ χ := by
  by_cases hlam : 0 < lam
  · obtain ⟨χ_sc, hχ_sc⟩ := schwartz_rescale_translate χ hlam x
    have hχ_eq : (fun z => ((Real.sqrt lam : ℝ) : ℂ) * χ (lam • (z - x))) = (χ_sc : R3 → ℂ) :=
      funext fun z => (hχ_sc z).symm
    have hF_sub := fourier_schwartz_sub r₁ r₂
    have hint : ∀ r : SchwartzMap R3 ℂ, Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 *
        (Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
          FourierTransform.fourier (r : R3 → ℂ) ξ *
          star (FourierTransform.fourier (χ_sc : R3 → ℂ) ξ)).re) volume := fun r => by
      have hr := freq_kin_integrable r
      have hc := freq_kin_integrable χ_sc
      have hFr : ∀ ξ, FourierTransform.fourier (r : R3 → ℂ) ξ = (FourierTransform.fourier r : SchwartzMap R3 ℂ) ξ :=
        fun ξ => (congrFun (SchwartzMap.fourier_coe r) ξ).symm
      have hFc : ∀ ξ, FourierTransform.fourier (χ_sc : R3 → ℂ) ξ = (FourierTransform.fourier χ_sc : SchwartzMap R3 ℂ) ξ :=
        fun ξ => (congrFun (SchwartzMap.fourier_coe χ_sc) ξ).symm
      refine ((hr.add hc).const_mul (1 / 2 : ℝ)).mono' ?_ (of_forall fun ξ => ?_)
      · simp_rw [hFr, hFc]
        exact ((continuous_norm.pow 2).mul (Complex.continuous_re.comp
          (((continuous_schrodMult τ).mul (FourierTransform.fourier r).continuous).mul
            (Complex.continuous_conj.comp (FourierTransform.fourier χ_sc).continuous)))).aestronglyMeasurable
      · rw [Real.norm_eq_abs]
        change |‖ξ‖ ^ 2 * (schrodMult τ ξ * FourierTransform.fourier (r : R3 → ℂ) ξ * star (FourierTransform.fourier (χ_sc : R3 → ℂ) ξ)).re| ≤ _
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        have hre : |(schrodMult τ ξ * FourierTransform.fourier (r : R3 → ℂ) ξ *
            star (FourierTransform.fourier (χ_sc : R3 → ℂ) ξ)).re| ≤
            ‖FourierTransform.fourier (r : R3 → ℂ) ξ‖ * ‖FourierTransform.fourier (χ_sc : R3 → ℂ) ξ‖ := by
          calc _ ≤ ‖schrodMult τ ξ * FourierTransform.fourier (r : R3 → ℂ) ξ *
                star (FourierTransform.fourier (χ_sc : R3 → ℂ) ξ)‖ := Complex.abs_re_le_norm _
            _ = ‖FourierTransform.fourier (r : R3 → ℂ) ξ‖ * ‖FourierTransform.fourier (χ_sc : R3 → ℂ) ξ‖ := by
                rw [norm_mul, norm_mul, norm_schrodMult, one_mul, norm_star]
        have hab : ‖FourierTransform.fourier (r : R3 → ℂ) ξ‖ * ‖FourierTransform.fourier (χ_sc : R3 → ℂ) ξ‖ ≤
            (1 / 2 : ℝ) * (‖FourierTransform.fourier (r : R3 → ℂ) ξ‖ ^ 2 + ‖FourierTransform.fourier (χ_sc : R3 → ℂ) ξ‖ ^ 2) := by
          nlinarith [sq_nonneg (‖FourierTransform.fourier (r : R3 → ℂ) ξ‖ - ‖FourierTransform.fourier (χ_sc : R3 → ℂ) ξ‖)]
        have hmul := mul_le_mul_of_nonneg_left (hre.trans hab) (sq_nonneg ‖ξ‖)
        dsimp only [Pi.add_apply]; linarith only [hmul]
    unfold W0Int; simp_rw [hχ_eq]
    have hpt : (fun ξ : R3 => ‖ξ‖ ^ 2 *
        (Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
          FourierTransform.fourier ((r₁ - r₂ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ *
          star (FourierTransform.fourier (χ_sc : R3 → ℂ) ξ)).re) =
        fun ξ => ‖ξ‖ ^ 2 * (Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
          FourierTransform.fourier (r₁ : R3 → ℂ) ξ * star (FourierTransform.fourier (χ_sc : R3 → ℂ) ξ)).re -
          ‖ξ‖ ^ 2 * (Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
          FourierTransform.fourier (r₂ : R3 → ℂ) ξ * star (FourierTransform.fourier (χ_sc : R3 → ℂ) ξ)).re := by
      ext ξ; rw [hF_sub ξ]; simp only [mul_sub, sub_mul, Complex.sub_re]
    rw [hpt, integral_sub (hint r₁) (hint r₂)]
  · -- lam ≤ 0: sqrt lam = 0 so everything is 0
    have hsq0 : Real.sqrt lam = 0 := Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hlam)
    unfold W0Int; simp [hsq0, Real.fourier_eq]

lemma W0Int_add_left (r₁ r₂ : SchwartzMap R3 ℂ) {lam : ℝ} (hlam : 0 < lam) (x : R3) (τ : ℝ) (χ : SchwartzMap R3 ℂ) :
    W0Int (r₁ + r₂) lam x τ χ = W0Int r₁ lam x τ χ + W0Int r₂ lam x τ χ := by
  have h1 := W0Int_sub_left r₁ (-r₂) lam x τ χ
  rw [sub_neg_eq_add] at h1
  have hneg : W0Int (-r₂) lam x τ χ = -W0Int r₂ lam x τ χ := by
    have h2 := W0Int_sub_left 0 r₂ lam x τ χ
    have h0 : W0Int 0 lam x τ χ = 0 := by
      unfold W0Int
      have hF0 : FourierTransform.fourier ((0 : SchwartzMap R3 ℂ) : R3 → ℂ) = 0 := by
        ext ξ; exact fourier_schwartz_zero ξ
      rw [hF0]; simp
    rw [zero_sub, h0, zero_sub] at h2; exact h2
  linarith only [h1, hneg]

-- Rescaled formula for W0Int of a profile ψ against another frame (lam', x', τ', χ)

lemma W0Int_profile_eq (φ ψ χ : SchwartzMap R3 ℂ) {lam lam' : ℝ} (hlam : 0 < lam) (hlam' : 0 < lam')
    (x x' : R3) (τ τ' : ℝ)
    (hψ : ∀ y : R3, (ψ : R3 → ℂ) y =
      Ufree (-τ) (fun z => ((Real.sqrt lam : ℝ) : ℂ) * φ (lam • (z - x))) y) :
    let r := lam / lam'
    let s := lam' ^ 2 * (τ - τ')
    let y := lam' • (x - x')
    W0Int ψ lam' x' τ' χ =
      ∫ η : R3, ‖η‖ ^ 2 *
        (schrodMult (-s) η * ((Real.sqrt r * r⁻¹ ^ 3 : ℝ) : ℂ) *
          (Real.fourierChar (-inner ℝ y η) • FourierTransform.fourier (φ : R3 → ℂ) (r⁻¹ • η)) *
          star (FourierTransform.fourier (χ : R3 → ℂ) η)).re := by
  intro r s y
  obtain ⟨χ_sc, hχ_sc⟩ := schwartz_rescale_translate χ hlam' x'
  have hχ_eq : (fun z => ((Real.sqrt lam' : ℝ) : ℂ) * χ (lam' • (z - x'))) = (χ_sc : R3 → ℂ) :=
    funext fun z => (hχ_sc z).symm
  unfold W0Int
  rw [hχ_eq]
  have hr_pos : 0 < r := div_pos hlam hlam'
  have hpt : ∀ ξ : R3,
      ‖ξ‖ ^ 2 *
        (Complex.exp ((-(4 * Real.pi ^ 2 * τ' * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
          FourierTransform.fourier (ψ : R3 → ℂ) ξ *
          star (FourierTransform.fourier (χ_sc : R3 → ℂ) ξ)).re =
      (lam' ^ (-3 : ℤ) : ℝ) *
        (‖lam'⁻¹ • ξ‖ ^ 2 *
          (schrodMult (-s) (lam'⁻¹ • ξ) * ((Real.sqrt r * r⁻¹ ^ 3 : ℝ) : ℂ) *
            (Real.fourierChar (-inner ℝ y (lam'⁻¹ • ξ)) • FourierTransform.fourier (φ : R3 → ℂ) (r⁻¹ • (lam'⁻¹ • ξ))) *
            star (FourierTransform.fourier (χ : R3 → ℂ) (lam'⁻¹ • ξ))).re) := fun ξ => by
    rw [fourier_profile_eq φ ψ hlam x τ hψ ξ, fourier_rescale_translate χ χ_sc hlam' x' hχ_sc ξ]
    have hsm : Complex.exp ((-(4 * Real.pi ^ 2 * τ' * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * schrodMult (-τ) ξ =
        schrodMult (-s) (lam'⁻¹ • ξ) := by
      unfold schrodMult
      rw [← Complex.exp_add, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam'), mul_pow]
      congr 1; dsimp only [s]; push_cast; have hlc : (lam' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam'.ne'; field_simp [hlc]; ring
    have hfc : (Real.fourierChar (-inner ℝ x ξ) : ℂ) * star (Real.fourierChar (-inner ℝ x' ξ) : ℂ) =
        (Real.fourierChar (-inner ℝ y (lam'⁻¹ • ξ)) : ℂ) := by
      rw [Real.fourierChar_apply, Real.fourierChar_apply, Real.fourierChar_apply,
        Complex.star_def, ← Complex.exp_conj]
      rw [← Complex.exp_add]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
      have hin : inner ℝ y (lam'⁻¹ • ξ) = inner ℝ (x - x') ξ := by
        dsimp only [y]; rw [inner_smul_left, inner_smul_right]; simp only [conj_trivial]
        rw [← mul_assoc, mul_inv_cancel₀ hlam'.ne', one_mul]
      rw [hin, inner_sub_left]; push_cast; ring
    have harg : lam⁻¹ • ξ = r⁻¹ • (lam'⁻¹ • ξ) := by
      rw [smul_smul]; congr 1; dsimp only [r]; field_simp [hlam.ne', hlam'.ne']
    have hcoef : (Real.sqrt lam * lam⁻¹ ^ 3) * (Real.sqrt lam' * lam'⁻¹ ^ 3) =
        (lam' ^ (-3 : ℤ) : ℝ) * (lam'⁻¹ ^ 2) * (Real.sqrt r * r⁻¹ ^ 3) := by
      rw [zpow_neg, zpow_ofNat]
      have hsr : Real.sqrt r = Real.sqrt lam / Real.sqrt lam' := Real.sqrt_div hlam.le lam'
      have hspos : Real.sqrt lam' ≠ 0 := (Real.sqrt_pos.mpr hlam').ne'
      have hsq : Real.sqrt lam' ^ 2 = lam' := Real.sq_sqrt hlam'.le
      dsimp only [r]; rw [hsr]
      field_simp [hlam.ne', hlam'.ne', hspos]
      rw [hsq]
    have hnorm_sc : ‖lam'⁻¹ • ξ‖ ^ 2 = lam'⁻¹ ^ 2 * ‖ξ‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam'), mul_pow]
    rw [hnorm_sc, ← harg]
    have hcmul : (Complex.exp ((-(4 * Real.pi ^ 2 * τ' * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
        (schrodMult (-τ) ξ * ((Real.sqrt lam * lam⁻¹ ^ 3 : ℝ) : ℂ) *
          (Real.fourierChar (-inner ℝ x ξ) • FourierTransform.fourier (φ : R3 → ℂ) (lam⁻¹ • ξ))) *
        star (((Real.sqrt lam' * lam'⁻¹ ^ 3 : ℝ) : ℂ) *
          (Real.fourierChar (-inner ℝ x' ξ) • FourierTransform.fourier (χ : R3 → ℂ) (lam'⁻¹ • ξ)))) =
        (((Real.sqrt lam * lam⁻¹ ^ 3) * (Real.sqrt lam' * lam'⁻¹ ^ 3) : ℝ) : ℂ) *
          (schrodMult (-s) (lam'⁻¹ • ξ) *
            (Real.fourierChar (-inner ℝ y (lam'⁻¹ • ξ)) • FourierTransform.fourier (φ : R3 → ℂ) (lam⁻¹ • ξ)) *
            star (FourierTransform.fourier (χ : R3 → ℂ) (lam'⁻¹ • ξ))) := by
      simp only [Circle.smul_def, smul_eq_mul, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
      rw [← hsm, ← hfc]
      simp only [Complex.star_def]; ring
    rw [hcmul]
    have hre1 : ((((Real.sqrt lam * lam⁻¹ ^ 3) * (Real.sqrt lam' * lam'⁻¹ ^ 3) : ℝ) : ℂ) *
        (schrodMult (-s) (lam'⁻¹ • ξ) *
          (Real.fourierChar (-inner ℝ y (lam'⁻¹ • ξ)) • FourierTransform.fourier (φ : R3 → ℂ) (lam⁻¹ • ξ)) *
          star (FourierTransform.fourier (χ : R3 → ℂ) (lam'⁻¹ • ξ)))).re =
        ((Real.sqrt lam * lam⁻¹ ^ 3) * (Real.sqrt lam' * lam'⁻¹ ^ 3)) *
        (schrodMult (-s) (lam'⁻¹ • ξ) *
          (Real.fourierChar (-inner ℝ y (lam'⁻¹ • ξ)) • FourierTransform.fourier (φ : R3 → ℂ) (lam⁻¹ • ξ)) *
          star (FourierTransform.fourier (χ : R3 → ℂ) (lam'⁻¹ • ξ))).re := by
      rw [Complex.re_ofReal_mul]
    have hre2 : (schrodMult (-s) (lam'⁻¹ • ξ) * ((Real.sqrt r * r⁻¹ ^ 3 : ℝ) : ℂ) *
        (Real.fourierChar (-inner ℝ y (lam'⁻¹ • ξ)) • FourierTransform.fourier (φ : R3 → ℂ) (lam⁻¹ • ξ)) *
        star (FourierTransform.fourier (χ : R3 → ℂ) (lam'⁻¹ • ξ))).re =
        (Real.sqrt r * r⁻¹ ^ 3) *
        (schrodMult (-s) (lam'⁻¹ • ξ) *
          (Real.fourierChar (-inner ℝ y (lam'⁻¹ • ξ)) • FourierTransform.fourier (φ : R3 → ℂ) (lam⁻¹ • ξ)) *
          star (FourierTransform.fourier (χ : R3 → ℂ) (lam'⁻¹ • ξ))).re := by
      have : schrodMult (-s) (lam'⁻¹ • ξ) * ((Real.sqrt r * r⁻¹ ^ 3 : ℝ) : ℂ) *
          (Real.fourierChar (-inner ℝ y (lam'⁻¹ • ξ)) • FourierTransform.fourier (φ : R3 → ℂ) (lam⁻¹ • ξ)) *
          star (FourierTransform.fourier (χ : R3 → ℂ) (lam'⁻¹ • ξ)) =
          ((Real.sqrt r * r⁻¹ ^ 3 : ℝ) : ℂ) *
          (schrodMult (-s) (lam'⁻¹ • ξ) *
            (Real.fourierChar (-inner ℝ y (lam'⁻¹ • ξ)) • FourierTransform.fourier (φ : R3 → ℂ) (lam⁻¹ • ξ)) *
            star (FourierTransform.fourier (χ : R3 → ℂ) (lam'⁻¹ • ξ))) := by ring
      rw [this, Complex.re_ofReal_mul]
    rw [hre1, hre2, hcoef]; ring
  simp_rw [hpt]
  rw [integral_const_mul,
    Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure R3))
      (f := fun η : R3 => ‖η‖ ^ 2 *
        (schrodMult (-s) η * ((Real.sqrt r * r⁻¹ ^ 3 : ℝ) : ℂ) *
          (Real.fourierChar (-inner ℝ y η) • FourierTransform.fourier (φ : R3 → ℂ) (r⁻¹ • η)) *
          star (FourierTransform.fourier (χ : R3 → ℂ) η)).re)
      lam'⁻¹ (hR := (inv_pos.mpr hlam').le),
    finrank_R3_lp, inv_pow, inv_inv, smul_eq_mul, zpow_neg, zpow_ofNat]
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 3 hlam'.ne'), one_mul]

-- Dispersive bound on the rescaled inner product for |s| > 0

lemma rescaled_inner_dispersive_bound (φ χ : SchwartzMap R3 ℂ) {r s : ℝ} (hr : 0 < r) (hs : s ≠ 0) (y : R3) :
    |∫ η : R3, ‖η‖ ^ 2 *
      (schrodMult (-s) η * ((Real.sqrt r * r⁻¹ ^ 3 : ℝ) : ℂ) *
        (Real.fourierChar (-inner ℝ y η) • FourierTransform.fourier (φ : R3 → ℂ) (r⁻¹ • η)) *
        star (FourierTransform.fourier (χ : R3 → ℂ) η)).re| ≤
      (4 * Real.pi * |s|) ^ (-(3 / 2 : ℝ)) * (r⁻¹ * Real.sqrt r⁻¹) *
        ((1 / (4 * Real.pi ^ 2)) * ∑ j : Fin 3,
          (∫ z : R3, ‖fderiv ℝ (φ : R3 → ℂ) z (single j 1)‖) *
          (∫ z : R3, ‖fderiv ℝ (χ : R3 → ℂ) z (single j 1)‖)) := by
  let djφ : Fin 3 → SchwartzMap R3 ℂ := fun j =>
    SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ φ)
  let djχ : Fin 3 → SchwartzMap R3 ℂ := fun j =>
    SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ χ)
  have hF_dj : ∀ (f : SchwartzMap R3 ℂ) (j : Fin 3) (ζ : R3),
      FourierTransform.fourier ((SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ f) : SchwartzMap R3 ℂ) : R3 → ℂ) ζ =
        (2 * Real.pi * Complex.I * (ζ j : ℂ)) * FourierTransform.fourier (f : R3 → ℂ) ζ := fun f j ζ => by
    let djf := SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ f)
    have hline : LineDeriv.lineDerivOp (single j (1 : ℝ)) f = djf := rfl
    have h := congr_arg (fun g : SchwartzMap R3 ℂ => g ζ) (SchwartzMap.fourier_lineDerivOp_eq f (single j (1 : ℝ)))
    rw [hline] at h
    have h1 : (FourierTransform.fourier djf : SchwartzMap R3 ℂ) ζ = FourierTransform.fourier (djf : R3 → ℂ) ζ :=
      congrFun (SchwartzMap.fourier_coe djf) ζ
    have h2 : (inner ℝ ζ (single j (1 : ℝ)) : ℝ) = ζ j := by rw [EuclideanSpace.inner_single_right]; simp
    have htemp : Function.HasTemperateGrowth (fun z : R3 => inner ℝ z (single j (1 : ℝ))) :=
      ((innerSL ℝ).flip (single j (1 : ℝ))).hasTemperateGrowth
    rw [← h1, h]
    simp only [SchwartzMap.smul_apply, smul_eq_mul]
    rw [SchwartzMap.smulLeftCLM_apply_apply htemp, h2, congrFun (SchwartzMap.fourier_coe f) ζ, Complex.real_smul]
    ring
  -- For each j, build rescaled Schwartz function g_j(z) = r^(3/2) * djφ j (r • (z - y))
  have hterm_j : ∀ j : Fin 3,
      Integrable (fun η : R3 => (η j) ^ 2 *
        (schrodMult (-s) η * ((Real.sqrt r * r⁻¹ ^ 3 : ℝ) : ℂ) *
          (Real.fourierChar (-inner ℝ y η) • FourierTransform.fourier (φ : R3 → ℂ) (r⁻¹ • η)) *
          star (FourierTransform.fourier (χ : R3 → ℂ) η)).re) volume ∧
      |∫ η : R3, (η j) ^ 2 *
        (schrodMult (-s) η * ((Real.sqrt r * r⁻¹ ^ 3 : ℝ) : ℂ) *
          (Real.fourierChar (-inner ℝ y η) • FourierTransform.fourier (φ : R3 → ℂ) (r⁻¹ • η)) *
          star (FourierTransform.fourier (χ : R3 → ℂ) η)).re| ≤
        (1 / (4 * Real.pi ^ 2)) * (4 * Real.pi * |s|) ^ (-(3 / 2 : ℝ)) * (r⁻¹ * Real.sqrt r⁻¹) *
          ((∫ z : R3, ‖(djφ j : R3 → ℂ) z‖) * (∫ z : R3, ‖(djχ j : R3 → ℂ) z‖)) := fun j => by
    obtain ⟨sc_j, hsc_j⟩ := schwartz_rescale_translate (djφ j) hr y
    let gj : SchwartzMap R3 ℂ := ((r : ℝ) : ℂ) • sc_j
    have hgj_apply : ∀ z : R3, (gj : R3 → ℂ) z = ((r * Real.sqrt r : ℝ) : ℂ) * (djφ j : R3 → ℂ) (r • (z - y)) := fun z => by
      dsimp only [gj]; rw [SchwartzMap.smul_apply, smul_eq_mul, hsc_j z, Complex.ofReal_mul]; ring
    have hF_gj : ∀ η : R3, FourierTransform.fourier (gj : R3 → ℂ) η =
        ((r * Real.sqrt r * r⁻¹ ^ 3 : ℝ) : ℂ) *
          (Real.fourierChar (-inner ℝ y η) • FourierTransform.fourier (djφ j : R3 → ℂ) (r⁻¹ • η)) := fun η => by
      have h1 : FourierTransform.fourier (gj : R3 → ℂ) η = ((r : ℝ) : ℂ) * FourierTransform.fourier (sc_j : R3 → ℂ) η :=
        fourier_schwartz_smul ((r : ℝ) : ℂ) sc_j η
      rw [h1, fourier_rescale_translate (djφ j) sc_j hr y hsc_j η]
      simp only [Circle.smul_def, smul_eq_mul, Complex.ofReal_mul]; ring
    have hpt_j : ∀ η : R3,
        (η j) ^ 2 *
          (schrodMult (-s) η * ((Real.sqrt r * r⁻¹ ^ 3 : ℝ) : ℂ) *
            (Real.fourierChar (-inner ℝ y η) • FourierTransform.fourier (φ : R3 → ℂ) (r⁻¹ • η)) *
            star (FourierTransform.fourier (χ : R3 → ℂ) η)).re =
        (1 / (4 * Real.pi ^ 2)) *
          (schrodMult (-s) η * FourierTransform.fourier (gj : R3 → ℂ) η *
            star (FourierTransform.fourier (djχ j : R3 → ℂ) η)).re := fun η => by
      rw [hF_gj η, hF_dj φ j (r⁻¹ • η), hF_dj χ j η]
      have hcoord : (r⁻¹ • η) j = r⁻¹ * η j := rfl
      rw [hcoord]
      have hcm : schrodMult (-s) η * (((r * Real.sqrt r * r⁻¹ ^ 3 : ℝ) : ℂ) *
          (Real.fourierChar (-inner ℝ y η) • ((2 * Real.pi * Complex.I * ((r⁻¹ * η j : ℝ) : ℂ)) *
            FourierTransform.fourier (φ : R3 → ℂ) (r⁻¹ • η)))) *
          star ((2 * Real.pi * Complex.I * ((η j : ℝ) : ℂ)) * FourierTransform.fourier (χ : R3 → ℂ) η) =
          ((4 * Real.pi ^ 2 * (η j) ^ 2 : ℝ) : ℂ) *
          (schrodMult (-s) η * ((Real.sqrt r * r⁻¹ ^ 3 : ℝ) : ℂ) *
            (Real.fourierChar (-inner ℝ y η) • FourierTransform.fourier (φ : R3 → ℂ) (r⁻¹ • η)) *
            star (FourierTransform.fourier (χ : R3 → ℂ) η)) := by
        simp only [Circle.smul_def, smul_eq_mul, star_mul, Complex.star_def, map_mul, map_ofNat, Complex.conj_ofReal,
          Complex.conj_I, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_ofNat]
        have hr_ne : ((r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        field_simp [hr_ne]
        ring_nf
        rw [hI2]; ring
      rw [hcm, Complex.re_ofReal_mul]
      have hpi2 : (4 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp [hpi2]
    -- Parseval: ∫ η, schrodMult (-s) η * F(gj) η * star(F(djχ j) η) = ∫ z, schrodFun (-s) gj z * star(djχ j z)
    have hparseval : ∫ η : R3, (schrodMult (-s) η * FourierTransform.fourier (gj : R3 → ℂ) η *
        star (FourierTransform.fourier (djχ j : R3 → ℂ) η)) =
        ∫ z : R3, schrodFun (-s) (gj : R3 → ℂ) z * star ((djχ j : R3 → ℂ) z) := by
      let uχ : L2R3 := ((djχ j).memLp 2 volume).toLp (djχ j : R3 → ℂ)
      let ug : L2R3 := (gj.memLp 2 volume).toLp (gj : R3 → ℂ)
      have hinner : @inner ℂ L2R3 _ uχ (schrodL2 (-s) ug) =
          @inner ℂ L2R3 _ (Lp.fourierTransformₗᵢ R3 ℂ uχ) (schrodMultL2 (-s) (Lp.fourierTransformₗᵢ R3 ℂ ug)) := by
        have h1 := ((Lp.fourierTransformₗᵢ R3 ℂ).inner_map_map uχ (schrodL2 (-s) ug)).symm
        refine h1.trans (congrArg (@inner ℂ L2R3 _ (Lp.fourierTransformₗᵢ R3 ℂ uχ)) ?_)
        change (Lp.fourierTransformₗᵢ R3 ℂ) ((Lp.fourierTransformₗᵢ R3 ℂ).symm (schrodMultL2 (-s) (Lp.fourierTransformₗᵢ R3 ℂ ug))) = _
        exact LinearIsometryEquiv.apply_symm_apply _ _
      have hlhs : @inner ℂ L2R3 _ uχ (schrodL2 (-s) ug) =
          ∫ z : R3, schrodFun (-s) (gj : R3 → ℂ) z * star ((djχ j : R3 → ℂ) z) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [((djχ j).memLp 2 volume).coeFn_toLp] with z hz
        rw [schrodFun_of_memLp (-s) (gj.memLp 2 volume), RCLike.inner_apply]; dsimp only [uχ, ug]; rw [hz]; rfl
      have hrhs : @inner ℂ L2R3 _ (Lp.fourierTransformₗᵢ R3 ℂ uχ)
          (schrodMultL2 (-s) (Lp.fourierTransformₗᵢ R3 ℂ ug)) =
          ∫ η : R3, schrodMult (-s) η * FourierTransform.fourier (gj : R3 → ℂ) η *
            star (FourierTransform.fourier (djχ j : R3 → ℂ) η) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [fourierL2_eq_ae_fourier (djχ j).integrable ((djχ j).memLp 2 volume),
          schrodMultL2_coeFn (-s) (Lp.fourierTransformₗᵢ R3 ℂ ug),
          fourierL2_eq_ae_fourier gj.integrable (gj.memLp 2 volume)] with η h1 h2 h3
        dsimp only [uχ, ug] at h2 ⊢
        rw [h1, h2, h3, RCLike.inner_apply]; rfl
      rw [← hrhs, ← hinner, hlhs]
    have hint_c : Integrable (fun η : R3 => schrodMult (-s) η * FourierTransform.fourier (gj : R3 → ℂ) η *
        star (FourierTransform.fourier (djχ j : R3 → ℂ) η)) volume := by
      have hFg : ∀ η, FourierTransform.fourier (gj : R3 → ℂ) η = (FourierTransform.fourier gj : SchwartzMap R3 ℂ) η :=
        fun η => (congrFun (SchwartzMap.fourier_coe gj) η).symm
      have hFc : ∀ η, FourierTransform.fourier (djχ j : R3 → ℂ) η = (FourierTransform.fourier (djχ j) : SchwartzMap R3 ℂ) η :=
        fun η => (congrFun (SchwartzMap.fourier_coe (djχ j)) η).symm
      obtain ⟨C, hC⟩ := (FourierTransform.fourier gj).decay' 0 0
      refine ((FourierTransform.fourier (djχ j)).integrable.norm.const_mul C).mono'
        (by simp_rw [hFg, hFc]; exact (((continuous_schrodMult (-s)).mul (FourierTransform.fourier gj).continuous).mul
          (Complex.continuous_conj.comp (FourierTransform.fourier (djχ j)).continuous)).aestronglyMeasurable)
        (of_forall fun η => ?_)
      rw [norm_mul, norm_mul, norm_schrodMult, one_mul, norm_star, hFg, hFc]
      have hb : ‖(FourierTransform.fourier gj : SchwartzMap R3 ℂ) η‖ ≤ C := by
        have h := hC η; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h; exact h
      exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
    have hint_real : Integrable (fun η : R3 => (η j) ^ 2 *
        (schrodMult (-s) η * ((Real.sqrt r * r⁻¹ ^ 3 : ℝ) : ℂ) *
          (Real.fourierChar (-inner ℝ y η) • FourierTransform.fourier (φ : R3 → ℂ) (r⁻¹ • η)) *
          star (FourierTransform.fourier (χ : R3 → ℂ) η)).re) volume := by
      simp_rw [hpt_j]; exact (Complex.reCLM.integrable_comp hint_c).const_mul _
    refine ⟨hint_real, ?_⟩
    simp_rw [hpt_j]
    rw [integral_const_mul, abs_mul, abs_of_pos (by positivity)]
    have hre_int : ∫ η : R3, (schrodMult (-s) η * FourierTransform.fourier (gj : R3 → ℂ) η *
        star (FourierTransform.fourier (djχ j : R3 → ℂ) η)).re =
        (∫ η : R3, schrodMult (-s) η * FourierTransform.fourier (gj : R3 → ℂ) η *
          star (FourierTransform.fourier (djχ j : R3 → ℂ) η)).re :=
      Complex.reCLM.integral_comp_comm hint_c
    rw [hre_int, hparseval]
    have hdisp := schrodFun_dispersive_L1_Linf (t := -s) (neg_ne_zero.mpr hs) gj.integrable (gj.memLp 2 volume)
    rw [abs_neg] at hdisp
    have hL1_gj : ∫ z : R3, ‖(gj : R3 → ℂ) z‖ = (r⁻¹ * Real.sqrt r⁻¹) * ∫ z : R3, ‖(djφ j : R3 → ℂ) z‖ := by
      have h1 : (fun z : R3 => ‖(gj : R3 → ℂ) z‖) =
          fun z => (r * Real.sqrt r) * ‖(djφ j : R3 → ℂ) (r • (z - y))‖ := by
        ext z; rw [hgj_apply z, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [h1, integral_const_mul]
      have hshift := integral_sub_right_eq_self (μ := (volume : Measure R3))
        (fun z : R3 => ‖(djφ j : R3 → ℂ) (r • z)‖) y
      rw [hshift, Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure R3))
        (f := fun z : R3 => ‖(djφ j : R3 → ℂ) z‖) r (hR := hr.le), finrank_R3_lp, smul_eq_mul]
      have hcoef : (r * Real.sqrt r) * (r ^ 3)⁻¹ = r⁻¹ * Real.sqrt r⁻¹ := by
        rw [Real.sqrt_inv]
        have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
        have hsr : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
        field_simp [hr.ne', hsr]; rw [hsq]
      rw [← mul_assoc, hcoef]
    have hbound : |(∫ z : R3, schrodFun (-s) (gj : R3 → ℂ) z * star ((djχ j : R3 → ℂ) z)).re| ≤
        (4 * Real.pi * |s|) ^ (-(3 / 2 : ℝ)) * (∫ z : R3, ‖(gj : R3 → ℂ) z‖) *
          (∫ z : R3, ‖(djχ j : R3 → ℂ) z‖) := by
      have h1 : |(∫ z : R3, schrodFun (-s) (gj : R3 → ℂ) z * star ((djχ j : R3 → ℂ) z)).re| ≤
          ‖∫ z : R3, schrodFun (-s) (gj : R3 → ℂ) z * star ((djχ j : R3 → ℂ) z)‖ :=
        Complex.abs_re_le_norm _
      refine h1.trans ((norm_integral_le_integral_norm _).trans ?_)
      have hint_prod : Integrable (fun z : R3 => ‖schrodFun (-s) (gj : R3 → ℂ) z * star ((djχ j : R3 → ℂ) z)‖) volume := by
        refine (((djχ j).integrable.norm).const_mul ((4 * Real.pi * |s|) ^ (-(3 / 2 : ℝ)) * ∫ z : R3, ‖(gj : R3 → ℂ) z‖)).mono'
          (((aestronglyMeasurable_schrodFun (-s) _).mul
            (Complex.continuous_conj.comp (djχ j).continuous).aestronglyMeasurable).norm) ?_
        filter_upwards [hdisp] with z hz
        rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_star]
        exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
      have hmono := integral_mono_ae hint_prod
        (((djχ j).integrable.norm).const_mul ((4 * Real.pi * |s|) ^ (-(3 / 2 : ℝ)) * ∫ z : R3, ‖(gj : R3 → ℂ) z‖))
        (by filter_upwards [hdisp] with z hz; rw [norm_mul, norm_star]; exact mul_le_mul_of_nonneg_right hz (norm_nonneg _))
      rw [integral_const_mul] at hmono
      exact hmono
    rw [hL1_gj] at hbound
    have hmul := mul_le_mul_of_nonneg_left hbound (by positivity : (0 : ℝ) ≤ 1 / (4 * Real.pi ^ 2))
    linarith only [hmul]
  -- Sum over j : Fin 3
  have hsum_eq : (∫ η : R3, ‖η‖ ^ 2 *
      (schrodMult (-s) η * ((Real.sqrt r * r⁻¹ ^ 3 : ℝ) : ℂ) *
        (Real.fourierChar (-inner ℝ y η) • FourierTransform.fourier (φ : R3 → ℂ) (r⁻¹ • η)) *
        star (FourierTransform.fourier (χ : R3 → ℂ) η)).re) =
      ∑ j : Fin 3, ∫ η : R3, (η j) ^ 2 *
        (schrodMult (-s) η * ((Real.sqrt r * r⁻¹ ^ 3 : ℝ) : ℂ) *
          (Real.fourierChar (-inner ℝ y η) • FourierTransform.fourier (φ : R3 → ℂ) (r⁻¹ • η)) *
          star (FourierTransform.fourier (χ : R3 → ℂ) η)).re := by
    rw [← integral_finset_sum Finset.univ fun j _ => (hterm_j j).1]
    congr 1; ext η
    rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]
    congr 1; refine Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]
  rw [hsum_eq]
  calc |∑ j : Fin 3, ∫ η : R3, (η j) ^ 2 * _|
      ≤ ∑ j : Fin 3, |∫ η : R3, (η j) ^ 2 * _| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin 3, (1 / (4 * Real.pi ^ 2)) * (4 * Real.pi * |s|) ^ (-(3 / 2 : ℝ)) * (r⁻¹ * Real.sqrt r⁻¹) *
          ((∫ z : R3, ‖(djφ j : R3 → ℂ) z‖) * (∫ z : R3, ‖(djχ j : R3 → ℂ) z‖)) :=
        Finset.sum_le_sum fun j _ => (hterm_j j).2
    _ = (4 * Real.pi * |s|) ^ (-(3 / 2 : ℝ)) * (r⁻¹ * Real.sqrt r⁻¹) *
          ((1 / (4 * Real.pi ^ 2)) * ∑ j : Fin 3,
            (∫ z : R3, ‖fderiv ℝ (φ : R3 → ℂ) z (single j 1)‖) *
            (∫ z : R3, ‖fderiv ℝ (χ : R3 → ℂ) z (single j 1)‖)) := by
        rw [← Finset.mul_sum]
        have hdj_eq : ∀ j : Fin 3, (∫ z : R3, ‖(djφ j : R3 → ℂ) z‖) * (∫ z : R3, ‖(djχ j : R3 → ℂ) z‖) =
            (∫ z : R3, ‖fderiv ℝ (φ : R3 → ℂ) z (single j 1)‖) * (∫ z : R3, ‖fderiv ℝ (χ : R3 → ℂ) z (single j 1)‖) := fun _ => rfl
        simp_rw [hdj_eq]; ring

-- Smoothness of schrodMult and fourierChar for compactly-supported Schwartz approximations

lemma contDiff_schrodMult_inf (s : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (schrodMult s) := by
  unfold schrodMult
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : R3 => -(4 * Real.pi ^ 2 * s * ‖ξ‖ ^ 2)) :=
    (contDiff_const.mul ((contDiff_norm_sq ℝ).of_le le_top)).neg
  exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp h1).mul contDiff_const)

lemma contDiff_fourierChar_inner_inf (y : R3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun η : R3 => (Real.fourierChar (-inner ℝ y η) : ℂ)) := by
  have hfun : (fun η : R3 => (Real.fourierChar (-inner ℝ y η) : ℂ)) =
      fun η => Complex.exp ((-(2 * Real.pi * inner ℝ y η) : ℝ) * Complex.I) := by
    ext η; rw [Real.fourierChar_apply]; congr 1; push_cast; ring
  rw [hfun]
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun η : R3 => inner ℝ y η) :=
    ((innerSL ℝ y).contDiff).of_le le_top
  exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hlin).neg).mul contDiff_const)

-- Riemann-Lebesgue decay for L^1 functions of the form F₀(η) = ‖η‖^2 * schrodMult * F(φ)(r⁻¹ • η) * star(F(χ)(η))

lemma riemann_lebesgue_profile_kernel (φ χ : SchwartzMap R3 ℂ) {r₀ : ℝ} (hr₀ : 0 < r₀) (s₀ : ℝ)
    (y : ℕ → R3) (hy : Tendsto (fun n => ‖y n‖) atTop atTop) :
    Tendsto (fun n => ∫ η : R3, ‖η‖ ^ 2 *
      (schrodMult (-s₀) η * ((Real.sqrt r₀ * r₀⁻¹ ^ 3 : ℝ) : ℂ) *
        (Real.fourierChar (-inner ℝ (y n) η) • FourierTransform.fourier (φ : R3 → ℂ) (r₀⁻¹ • η)) *
        star (FourierTransform.fourier (χ : R3 → ℂ) η)).re) atTop (𝓝 0) := by
  let F₀ : R3 → ℂ := fun η => ((‖η‖ ^ 2 * (Real.sqrt r₀ * r₀⁻¹ ^ 3) : ℝ) : ℂ) *
    schrodMult (-s₀) η * FourierTransform.fourier (φ : R3 → ℂ) (r₀⁻¹ • η) *
    star (FourierTransform.fourier (χ : R3 → ℂ) η)
  have hFφ : ∀ ζ, FourierTransform.fourier (φ : R3 → ℂ) ζ = (FourierTransform.fourier φ : SchwartzMap R3 ℂ) ζ :=
    fun ζ => (congrFun (SchwartzMap.fourier_coe φ) ζ).symm
  have hFχ : ∀ η, FourierTransform.fourier (χ : R3 → ℂ) η = (FourierTransform.fourier χ : SchwartzMap R3 ℂ) η :=
    fun η => (congrFun (SchwartzMap.fourier_coe χ) η).symm
  have hF₀_cd : ContDiff ℝ (⊤ : ℕ∞) F₀ := by
    dsimp only [F₀]
    simp_rw [hFφ, hFχ]
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun η : R3 => ((‖η‖ ^ 2 * (Real.sqrt r₀ * r₀⁻¹ ^ 3) : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (((contDiff_norm_sq ℝ).of_le le_top).mul contDiff_const)
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun η : R3 => (FourierTransform.fourier φ : SchwartzMap R3 ℂ) (r₀⁻¹ • η)) :=
      (FourierTransform.fourier φ).smooth'.comp (contDiff_const_smul_R3 r₀⁻¹)
    have h3 : ContDiff ℝ (⊤ : ℕ∞) (fun η : R3 => star ((FourierTransform.fourier χ : SchwartzMap R3 ℂ) η)) :=
      Complex.conjCLE.contDiff.comp (FourierTransform.fourier χ).smooth'
    exact ((h1.mul (contDiff_schrodMult_inf (-s₀))).mul h2).mul h3
  have hF₀_int : Integrable F₀ volume := by
    obtain ⟨Cφ, hCφ⟩ := (FourierTransform.fourier φ).decay' 0 0
    refine (((FourierTransform.fourier χ).integrable_pow_mul volume 2).const_mul (Real.sqrt r₀ * r₀⁻¹ ^ 3 * Cφ)).mono'
      hF₀_cd.continuous.aestronglyMeasurable (of_forall fun η => ?_)
    dsimp only [F₀]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), norm_schrodMult, mul_one, norm_star, hFφ, hFχ]
    have hb : ‖(FourierTransform.fourier φ : SchwartzMap R3 ℂ) (r₀⁻¹ • η)‖ ≤ Cφ := by
      have h := hCφ (r₀⁻¹ • η); simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h; exact h
    have hmul := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ ‖η‖ ^ 2 * (Real.sqrt r₀ * r₀⁻¹ ^ 3))
    have hmul2 := mul_le_mul_of_nonneg_right hmul (norm_nonneg ((FourierTransform.fourier χ : SchwartzMap R3 ℂ) η))
    linarith only [hmul2]
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Choose R > 0 so ∫_{‖η‖ ≥ R} ‖F₀ η‖ < ε / 2
  have htail : Tendsto (fun R : ℝ => ∫ η : R3, Set.indicator {η : R3 | R ≤ ‖η‖} (fun η => ‖F₀ η‖) η) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _η : R3, (0 : ℝ) by simp]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun η => ‖F₀ η‖) ?_ ?_ hF₀_int.norm ?_
    · exact Eventually.of_forall fun R =>
        (hF₀_int.norm.aestronglyMeasurable).indicator (isClosed_le continuous_const continuous_norm).measurableSet
    · exact Eventually.of_forall fun R => of_forall fun η => by
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => norm_nonneg _) _)]
        by_cases h : η ∈ {η : R3 | R ≤ ‖η‖} <;> simp [h]
    · exact of_forall fun η => tendsto_const_nhds.congr' (by
        filter_upwards [Filter.eventually_gt_atTop ‖η‖] with R hR
        rw [Set.indicator_of_notMem]; simp only [Set.mem_setOf_eq, not_le]; exact hR)
  rw [Metric.tendsto_atTop] at htail
  obtain ⟨R₀, hR₀⟩ := htail (ε / 2) (by positivity)
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hR_tail : ∫ η : R3, Set.indicator {η : R3 | R ≤ ‖η‖} (fun η => ‖F₀ η‖) η < ε / 2 := by
    have h1 := hR₀ R (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ =>
      Set.indicator_nonneg (fun _ _ => norm_nonneg _) _)] at h1
    exact h1
  let b : ContDiffBump (0 : R3) := ⟨R, 2 * R, hR_pos, by linarith⟩
  let g_fun : R3 → ℂ := fun η => ((b η : ℝ) : ℂ) * F₀ η
  have hg_supp : HasCompactSupport g_fun := (b.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g_fun := (Complex.ofRealCLM.contDiff.comp b.contDiff).mul hF₀_cd
  let gS : SchwartzMap R3 ℂ := hg_supp.toSchwartzMap hg_cd
  let FgS : SchwartzMap R3 ℂ := FourierTransform.fourier gS
  obtain ⟨C₁, hC₁⟩ := FgS.decay' 1 0
  have hC₁_nn : 0 ≤ C₁ := by
    have h := hC₁ 0; simp only [norm_zero, pow_one, zero_mul] at h
    exact le_trans (by positivity) h
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp hy) (max 1 (2 * (C₁ + 1) / ε)))
  refine ⟨N₀, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hI_eq : ∫ η : R3, ‖η‖ ^ 2 *
      (schrodMult (-s₀) η * ((Real.sqrt r₀ * r₀⁻¹ ^ 3 : ℝ) : ℂ) *
        (Real.fourierChar (-inner ℝ (y n) η) • FourierTransform.fourier (φ : R3 → ℂ) (r₀⁻¹ • η)) *
        star (FourierTransform.fourier (χ : R3 → ℂ) η)).re =
      (∫ η : R3, Real.fourierChar (-inner ℝ (y n) η) • F₀ η).re := by
    have hint_yn : Integrable (fun η : R3 => Real.fourierChar (-inner ℝ (y n) η) • F₀ η) volume := by
      refine hF₀_int.norm.mono' (((contDiff_fourierChar_inner_inf (y n)).continuous.mul hF₀_cd.continuous).aestronglyMeasurable.congr
        (of_forall fun η => by simp [Circle.smul_def, smul_eq_mul])) (of_forall fun η => ?_)
      rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul]
    change _ = Complex.reCLM (∫ η : R3, Real.fourierChar (-inner ℝ (y n) η) • F₀ η)
    rw [← Complex.reCLM.integral_comp_comm hint_yn]
    refine integral_congr_ae (of_forall fun η => ?_)
    dsimp only [Complex.reCLM_apply, F₀]
    have hcm : (Real.fourierChar (-inner ℝ (y n) η) : ℂ) •
        (((‖η‖ ^ 2 * (Real.sqrt r₀ * r₀⁻¹ ^ 3) : ℝ) : ℂ) * schrodMult (-s₀) η *
          FourierTransform.fourier (φ : R3 → ℂ) (r₀⁻¹ • η) * star (FourierTransform.fourier (χ : R3 → ℂ) η)) =
        ((‖η‖ ^ 2 : ℝ) : ℂ) *
          (schrodMult (-s₀) η * ((Real.sqrt r₀ * r₀⁻¹ ^ 3 : ℝ) : ℂ) *
            (Real.fourierChar (-inner ℝ (y n) η) • FourierTransform.fourier (φ : R3 → ℂ) (r₀⁻¹ • η)) *
            star (FourierTransform.fourier (χ : R3 → ℂ) η)) := by
      simp only [Circle.smul_def, smul_eq_mul, Complex.ofReal_mul]; ring
    have hsm : Real.fourierChar (-inner ℝ (y n) η) • F₀ η =
        ((‖η‖ ^ 2 : ℝ) : ℂ) *
          (schrodMult (-s₀) η * ((Real.sqrt r₀ * r₀⁻¹ ^ 3 : ℝ) : ℂ) *
            (Real.fourierChar (-inner ℝ (y n) η) • FourierTransform.fourier (φ : R3 → ℂ) (r₀⁻¹ • η)) *
            star (FourierTransform.fourier (χ : R3 → ℂ) η)) := by
      dsimp only [F₀]; simp only [Circle.smul_def, smul_eq_mul, Complex.ofReal_mul]; ring
    rw [hsm, Complex.re_ofReal_mul]
  rw [hI_eq]
  have hsplit : ‖∫ η : R3, Real.fourierChar (-inner ℝ (y n) η) • F₀ η‖ ≤
      ‖∫ η : R3, Real.fourierChar (-inner ℝ (y n) η) • g_fun η‖ +
      ‖∫ η : R3, Real.fourierChar (-inner ℝ (y n) η) • (F₀ η - g_fun η)‖ := by
    have h1 : Integrable (fun η : R3 => Real.fourierChar (-inner ℝ (y n) η) • g_fun η) volume := by
      refine gS.integrable.norm.mono'
        (((contDiff_fourierChar_inner_inf (y n)).continuous.mul hg_cd.continuous).aestronglyMeasurable.congr
          (of_forall fun η => by simp [Circle.smul_def, smul_eq_mul]))
        (of_forall fun η => by rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul]; rfl)
    have h2 : Integrable (fun η : R3 => Real.fourierChar (-inner ℝ (y n) η) • (F₀ η - g_fun η)) volume := by
      refine (hF₀_int.sub gS.integrable).norm.mono'
        (((contDiff_fourierChar_inner_inf (y n)).continuous.mul (hF₀_cd.continuous.sub hg_cd.continuous)).aestronglyMeasurable.congr
          (of_forall fun η => by simp [Circle.smul_def, smul_eq_mul]))
        (of_forall fun η => by rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul]; rfl)
    have heq : (fun η : R3 => Real.fourierChar (-inner ℝ (y n) η) • F₀ η) =
        fun η => Real.fourierChar (-inner ℝ (y n) η) • g_fun η +
          Real.fourierChar (-inner ℝ (y n) η) • (F₀ η - g_fun η) := by
      ext η; rw [← smul_add, add_sub_cancel]
    rw [heq, integral_add h1 h2]
    exact norm_add_le _ _
  have hterm1 : ‖∫ η : R3, Real.fourierChar (-inner ℝ (y n) η) • g_fun η‖ < ε / 2 := by
    have hF_eq : ∫ η : R3, Real.fourierChar (-inner ℝ (y n) η) • g_fun η = FgS (y n) := by
      have hsymm : ∀ η : R3, inner ℝ (y n) η = inner ℝ η (y n) := fun η => real_inner_comm _ _
      simp_rw [hsymm]
      change FourierTransform.fourier (gS : R3 → ℂ) (y n) = FgS (y n)
      exact (congrFun (SchwartzMap.fourier_coe gS) (y n)).symm
    rw [hF_eq]
    have hdec := hC₁ (y n)
    simp only [pow_one, norm_iteratedFDeriv_zero] at hdec
    have hyn_ge : max 1 (2 * (C₁ + 1) / ε) ≤ ‖y n‖ := hN₀ n hn
    have hyn_pos : 0 < ‖y n‖ := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) hyn_ge)
    have hyn_ge2 : 2 * (C₁ + 1) / ε ≤ ‖y n‖ := le_trans (le_max_right _ _) hyn_ge
    have h1 : ‖FgS (y n)‖ ≤ C₁ / ‖y n‖ := (le_div_iff₀ hyn_pos).mpr (by rw [mul_comm]; exact hdec)
    have h2 : C₁ / ‖y n‖ < ε / 2 := by
      rw [div_lt_iff₀ hyn_pos]
      have h3 : 2 * (C₁ + 1) ≤ ‖y n‖ * ε := (div_le_iff₀ hε).mp hyn_ge2
      have h4 : C₁ < C₁ + 1 := by linarith
      linarith only [h3, h4]
    exact lt_of_le_of_lt h1 h2
  have hterm2 : ‖∫ η : R3, Real.fourierChar (-inner ℝ (y n) η) • (F₀ η - g_fun η)‖ < ε / 2 := by
    refine (norm_integral_le_integral_norm _).trans_lt ?_
    have hint_diff : Integrable (fun η : R3 => ‖Real.fourierChar (-inner ℝ (y n) η) • (F₀ η - g_fun η)‖) volume := by
      refine (hF₀_int.sub gS.integrable).norm.congr (of_forall fun η => ?_)
      dsimp only [Pi.sub_apply]; rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul]; rfl
    have hint_ind : Integrable (fun η : R3 => Set.indicator {η : R3 | R ≤ ‖η‖} (fun η => ‖F₀ η‖) η) volume :=
      hF₀_int.norm.indicator (isClosed_le continuous_const continuous_norm).measurableSet
    have hmono := integral_mono hint_diff hint_ind fun η => by
      rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul]
      dsimp only [g_fun]
      have hfac : F₀ η - ((b η : ℝ) : ℂ) * F₀ η = (((1 - b η : ℝ) : ℂ)) * F₀ η := by
        rw [Complex.ofReal_sub, Complex.ofReal_one]; ring
      rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr b.le_one)]
      by_cases hR : R ≤ ‖η‖
      · rw [Set.indicator_of_mem (show η ∈ {η : R3 | R ≤ ‖η‖} from hR)]
        calc (1 - b η) * ‖F₀ η‖ ≤ 1 * ‖F₀ η‖ := mul_le_mul_of_nonneg_right (by linarith [b.nonneg' η]) (norm_nonneg _)
          _ = ‖F₀ η‖ := one_mul _
      · push Not at hR
        have hb1 : b η = 1 := b.one_of_mem_closedBall (by simp [b, Metric.mem_closedBall, dist_zero_right, hR.le])
        rw [hb1, sub_self, zero_mul]
        exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
    exact lt_of_le_of_lt hmono hR_tail
  have habs := Complex.abs_re_le_norm (∫ η : R3, Real.fourierChar (-inner ℝ (y n) η) • F₀ η)
  linarith only [habs, hsplit, hterm1, hterm2]

-- Helper: extract strictly increasing subsequence from ¬ Tendsto to 0 or unbounded sequence

lemma exists_subseq_of_frequently {P : ℕ → Prop} (hf : ∃ᶠ n in atTop, P n) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ m, P (k m) :=
  Filter.extraction_of_frequently_atTop hf

-- Master lemma: Orthogonal frames have vanishing Ḣ^1 inner product

lemma W0Int_orth_tendsto_zero (φ χ : SchwartzMap R3 ℂ) (ψ : ℕ → SchwartzMap R3 ℂ)
    (lam lam' : ℕ → ℝ) (x x' : ℕ → R3) (τ τ' : ℕ → ℝ)
    (hψ : ∀ n, 0 < lam n ∧ ∀ y, (ψ n : R3 → ℂ) y =
      Ufree (-(τ n)) (fun z => ((Real.sqrt (lam n) : ℝ) : ℂ) * φ (lam n • (z - x n))) y)
    (hlam' : ∀ n, 0 < lam' n)
    (horth : OrthPair lam lam' x x' τ τ') :
    Tendsto (fun n => W0Int (ψ n) (lam' n) (x' n) (τ' n) χ) atTop (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε₀, hε₀, hfreq⟩ := hnot
  have hf : ∃ᶠ n in atTop, ε₀ ≤ |W0Int (ψ n) (lam' n) (x' n) (τ' n) χ| := by
    rw [Filter.frequently_atTop]
    intro N; obtain ⟨n, hn, hdist⟩ := hfreq N
    rw [Real.dist_eq, sub_zero] at hdist
    exact ⟨n, hn, hdist⟩
  obtain ⟨k, hk_mono, hk_ge⟩ := exists_subseq_of_frequently hf
  -- Work along subsequence k
  let r : ℕ → ℝ := fun m => lam (k m) / lam' (k m)
  let s : ℕ → ℝ := fun m => lam' (k m) ^ 2 * (τ (k m) - τ' (k m))
  let y : ℕ → R3 := fun m => lam' (k m) • (x (k m) - x' (k m))
  have hr_pos : ∀ m, 0 < r m := fun m => div_pos (hψ (k m)).1 (hlam' (k m))
  have hW_eq : ∀ m, W0Int (ψ (k m)) (lam' (k m)) (x' (k m)) (τ' (k m)) χ =
      ∫ η : R3, ‖η‖ ^ 2 *
        (schrodMult (-(s m)) η * ((Real.sqrt (r m) * (r m)⁻¹ ^ 3 : ℝ) : ℂ) *
          (Real.fourierChar (-inner ℝ (y m) η) • FourierTransform.fourier (φ : R3 → ℂ) ((r m)⁻¹ • η)) *
          star (FourierTransform.fourier (χ : R3 → ℂ) η)).re := fun m =>
    W0Int_profile_eq φ (ψ (k m)) χ (hψ (k m)).1 (hlam' (k m)) (x (k m)) (x' (k m)) (τ (k m)) (τ' (k m)) (hψ (k m)).2
  -- Case 1: r m unbounded above
  by_cases hr_hi : ∃ B : ℝ, ∀ m, r m ≤ B
  · -- Case 2: (r m)⁻¹ unbounded above
    by_cases hr_lo : ∃ B : ℝ, ∀ m, (r m)⁻¹ ≤ B
    · obtain ⟨B₁, hB₁⟩ := hr_hi
      obtain ⟨B₂, hB₂⟩ := hr_lo
      set B : ℝ := max (max B₁ B₂) 1
      have hB_ge1 : 1 ≤ B := le_max_right _ _
      have hB_pos : 0 < B := lt_of_lt_of_le one_pos hB_ge1
      have hr_le : ∀ m, r m ≤ B := fun m => le_trans (hB₁ m) (le_trans (le_max_left _ _) (le_max_left _ _))
      have hrinv_le : ∀ m, (r m)⁻¹ ≤ B := fun m => le_trans (hB₂ m) (le_trans (le_max_right _ _) (le_max_left _ _))
      have hr_ge : ∀ m, B⁻¹ ≤ r m := fun m => (inv_le_comm₀ (hr_pos m) hB_pos).mp (hrinv_le m)
      -- Case 3: |s m| unbounded above
      by_cases hs_bdd : ∃ Bs : ℝ, ∀ m, |s m| ≤ Bs
      · -- Both r m ∈ [B⁻¹, B] and s m ∈ [-Bs, Bs] are bounded; hence ‖y m‖ → ∞!
        obtain ⟨Bs, hBs⟩ := hs_bdd
        set Bs' : ℝ := max Bs 0
        have hBs'_nn : 0 ≤ Bs' := le_max_right _ _
        have hs_mem : ∀ m, s m ∈ Icc (-Bs') Bs' := fun m => by
          have h1 : |s m| ≤ Bs' := le_trans (hBs m) (le_max_left _ _)
          exact abs_le.mp h1
        have hr_mem : ∀ m, r m ∈ Icc B⁻¹ B := fun m => ⟨hr_ge m, hr_le m⟩
        obtain ⟨r₀, hr₀_mem, k₁, hk₁_mono, hr_lim⟩ := isCompact_Icc.tendsto_subseq hr_mem
        obtain ⟨s₀, _hs₀_mem, k₂, hk₂_mono, hs_lim⟩ := isCompact_Icc.tendsto_subseq (fun j => hs_mem (k₁ j))
        have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (inv_pos.mpr hB_pos) hr₀_mem.1
        let idx : ℕ → ℕ := fun j => k₁ (k₂ j)
        have hidx_mono : StrictMono idx := hk₁_mono.comp hk₂_mono
        have hr_lim' : Tendsto (fun j => r (idx j)) atTop (𝓝 r₀) := hr_lim.comp hk₂_mono.tendsto_atTop
        have hs_lim' : Tendsto (fun j => s (idx j)) atTop (𝓝 s₀) := hs_lim
        -- Show ‖y (idx j)‖ → ∞ from horth
        have hy_inf : Tendsto (fun j => ‖y (idx j)‖) atTop atTop := by
          rw [Filter.tendsto_atTop]
          intro M
          obtain ⟨N₀, hN₀⟩ := horth (2 * B + B * Bs' + Real.sqrt B * max M 0)
          rw [Filter.eventually_atTop]
          refine ⟨N₀, fun j hj => ?_⟩
          have hge : N₀ ≤ k (idx j) := le_trans hj (le_trans (hidx_mono.id_le j) (hk_mono.id_le _))
          have hD := hN₀ (k (idx j)) hge
          have h1 : lam (k (idx j)) / lam' (k (idx j)) ≤ B := hr_le (idx j)
          have h2 : lam' (k (idx j)) / lam (k (idx j)) ≤ B := by
            have : lam' (k (idx j)) / lam (k (idx j)) = (r (idx j))⁻¹ := by dsimp only [r]; rw [inv_div]
            rw [this]; exact hrinv_le (idx j)
          have h3 : lam (k (idx j)) * lam' (k (idx j)) * |τ (k (idx j)) - τ' (k (idx j))| ≤ B * Bs' := by
            have heq : lam (k (idx j)) * lam' (k (idx j)) * |τ (k (idx j)) - τ' (k (idx j))| =
                r (idx j) * |s (idx j)| := by
              dsimp only [r, s]; rw [abs_mul, abs_of_pos (sq_pos_of_pos (hlam' (k (idx j))))]
              field_simp [(hlam' (k (idx j))).ne']
            rw [heq]
            exact mul_le_mul (hr_le (idx j)) (le_trans (hBs (idx j)) (le_max_left _ _)) (abs_nonneg _) hB_pos.le
          have h4 : Real.sqrt (lam (k (idx j)) * lam' (k (idx j))) * ‖x (k (idx j)) - x' (k (idx j))‖ ≤
              Real.sqrt B * ‖y (idx j)‖ := by
            have hy_norm : ‖y (idx j)‖ = lam' (k (idx j)) * ‖x (k (idx j)) - x' (k (idx j))‖ := by
              dsimp only [y]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hlam' (k (idx j)))]
            rw [hy_norm]
            have hcoef : Real.sqrt (lam (k (idx j)) * lam' (k (idx j))) = Real.sqrt (r (idx j)) * lam' (k (idx j)) := by
              have hlj := hlam' (k (idx j))
              rw [← Real.sqrt_sq hlj.le, ← Real.sqrt_mul (hr_pos (idx j)).le]
              congr 1; dsimp only [r]; field_simp [hlj.ne']; rw [Real.sqrt_sq hlj.le]
            rw [hcoef, mul_assoc]
            have hlj := hlam' (k (idx j))
            exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hr_le (idx j))) (by positivity)
          have h5 : Real.sqrt B * max M 0 ≤ Real.sqrt B * ‖y (idx j)‖ := by linarith only [hD, h1, h2, h3, h4]
          have h6 : max M 0 ≤ ‖y (idx j)‖ := le_of_mul_le_mul_left h5 (Real.sqrt_pos.mpr hB_pos)
          exact le_trans (le_max_left M 0) h6
        -- Compare integrand at (r(idx j), s(idx j)) with limit kernel at (r₀, s₀) via DCT
        have hFφ : ∀ ζ, FourierTransform.fourier (φ : R3 → ℂ) ζ = (FourierTransform.fourier φ : SchwartzMap R3 ℂ) ζ :=
          fun ζ => (congrFun (SchwartzMap.fourier_coe φ) ζ).symm
        have hFχ : ∀ η, FourierTransform.fourier (χ : R3 → ℂ) η = (FourierTransform.fourier χ : SchwartzMap R3 ℂ) η :=
          fun η => (congrFun (SchwartzMap.fourier_coe χ) η).symm
        obtain ⟨Cφ, hCφ⟩ := (FourierTransform.fourier φ).decay' 0 0
        have hCφ_nn : 0 ≤ Cφ := by
          have h := hCφ 0; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
          exact le_trans (norm_nonneg _) h
        let G : ℕ → R3 → ℂ := fun j η =>
          schrodMult (-(s (idx j))) η * ((Real.sqrt (r (idx j)) * (r (idx j))⁻¹ ^ 3 : ℝ) : ℂ) *
            FourierTransform.fourier (φ : R3 → ℂ) ((r (idx j))⁻¹ • η)
        let G₀ : R3 → ℂ := fun η =>
          schrodMult (-s₀) η * ((Real.sqrt r₀ * r₀⁻¹ ^ 3 : ℝ) : ℂ) *
            FourierTransform.fourier (φ : R3 → ℂ) (r₀⁻¹ • η)
        have hdiff_lim : Tendsto (fun j => ∫ η : R3, ‖η‖ ^ 2 * ‖G j η - G₀ η‖ * ‖FourierTransform.fourier (χ : R3 → ℂ) η‖) atTop (𝓝 0) := by
          have hdom : Integrable (fun η : R3 => (2 * Real.sqrt B * B ^ 3 * Cφ) * (‖η‖ ^ 2 * ‖(FourierTransform.fourier χ : SchwartzMap R3 ℂ) η‖)) volume :=
            ((FourierTransform.fourier χ).integrable_pow_mul volume 2).const_mul _
          rw [show (0 : ℝ) = ∫ _η : R3, (0 : ℝ) by simp]
          refine MeasureTheory.tendsto_integral_of_dominated_convergence _ ?_ hdom ?_ ?_
          · intro j
            have hcG : Continuous (G j) := by
              dsimp only [G]; simp_rw [hFφ]
              exact ((continuous_schrodMult _).mul continuous_const).mul
                ((FourierTransform.fourier φ).continuous.comp (contDiff_const_smul_R3 _).continuous)
            have hcG0 : Continuous G₀ := by
              dsimp only [G₀]; simp_rw [hFφ]
              exact ((continuous_schrodMult _).mul continuous_const).mul
                ((FourierTransform.fourier φ).continuous.comp (contDiff_const_smul_R3 _).continuous)
            simp_rw [hFχ]
            exact (((continuous_norm.pow 2).mul (hcG.sub hcG0).norm).mul (FourierTransform.fourier χ).continuous.norm).aestronglyMeasurable
          · intro j; refine of_forall fun η => ?_
            rw [Real.norm_of_nonneg (by positivity), hFχ]
            have hGj_le : ‖G j η‖ ≤ Real.sqrt B * B ^ 3 * Cφ := by
              dsimp only [G]
              have hrj : 0 < r (idx j) := hr_pos (idx j)
              rw [norm_mul, norm_mul, norm_schrodMult, one_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos (by positivity), hFφ]
              have h1 : Real.sqrt (r (idx j)) ≤ Real.sqrt B := Real.sqrt_le_sqrt (hr_le (idx j))
              have h2 : (r (idx j))⁻¹ ^ 3 ≤ B ^ 3 := pow_le_pow_left₀ (by positivity) (hrinv_le (idx j)) 3
              have h3 : ‖(FourierTransform.fourier φ : SchwartzMap R3 ℂ) ((r (idx j))⁻¹ • η)‖ ≤ Cφ := by
                have h := hCφ ((r (idx j))⁻¹ • η); simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h; exact h
              exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (norm_nonneg _) (by positivity)
            have hG0_le : ‖G₀ η‖ ≤ Real.sqrt B * B ^ 3 * Cφ := by
              dsimp only [G₀]
              have hrj : 0 < r (idx j) := hr_pos (idx j)
              rw [norm_mul, norm_mul, norm_schrodMult, one_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos (by positivity), hFφ]
              have h1 : Real.sqrt r₀ ≤ Real.sqrt B := Real.sqrt_le_sqrt hr₀_mem.2
              have h2 : r₀⁻¹ ^ 3 ≤ B ^ 3 := pow_le_pow_left₀ (by positivity) ((inv_le_comm₀ hr₀_pos hB_pos).mpr hr₀_mem.1) 3
              have h3 : ‖(FourierTransform.fourier φ : SchwartzMap R3 ℂ) (r₀⁻¹ • η)‖ ≤ Cφ := by
                have h := hCφ (r₀⁻¹ • η); simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h; exact h
              exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (norm_nonneg _) (by positivity)
            have hsub : ‖G j η - G₀ η‖ ≤ 2 * Real.sqrt B * B ^ 3 * Cφ := by
              calc ‖G j η - G₀ η‖ ≤ ‖G j η‖ + ‖G₀ η‖ := norm_sub_le _ _
                _ ≤ _ := by linarith only [hGj_le, hG0_le]
            have hmul := mul_le_mul_of_nonneg_left hsub (sq_nonneg ‖η‖)
            have hmul2 := mul_le_mul_of_nonneg_right hmul (norm_nonneg ((FourierTransform.fourier χ : SchwartzMap R3 ℂ) η))
            linarith only [hmul2]
          · refine of_forall fun η => ?_
            have hsm_lim : Tendsto (fun j => schrodMult (-(s (idx j))) η) atTop (𝓝 (schrodMult (-s₀) η)) := by
              unfold schrodMult
              exact (Complex.continuous_exp.tendsto _).comp
                (((Complex.continuous_ofReal.tendsto _).comp
                  ((((tendsto_const_nhds.mul hs_lim'.neg).mul tendsto_const_nhds).neg))).mul_const Complex.I)
            have hco_lim : Tendsto (fun j => ((Real.sqrt (r (idx j)) * (r (idx j))⁻¹ ^ 3 : ℝ) : ℂ)) atTop
                (𝓝 (((Real.sqrt r₀ * r₀⁻¹ ^ 3 : ℝ) : ℂ))) :=
              (Complex.continuous_ofReal.tendsto _).comp
                (((Real.continuous_sqrt.tendsto _).comp hr_lim').mul ((hr_lim'.inv₀ hr₀_pos.ne').pow 3))
            have hφ_lim : Tendsto (fun j => FourierTransform.fourier (φ : R3 → ℂ) ((r (idx j))⁻¹ • η)) atTop
                (𝓝 (FourierTransform.fourier (φ : R3 → ℂ) (r₀⁻¹ • η))) := by
              simp_rw [hFφ]
              exact ((FourierTransform.fourier φ).continuous.tendsto _).comp
                ((hr_lim'.inv₀ hr₀_pos.ne').smul_const η)
            have hG_lim : Tendsto (fun j => G j η) atTop (𝓝 (G₀ η)) := (hsm_lim.mul hco_lim).mul hφ_lim
            have h0 : Tendsto (fun j => ‖η‖ ^ 2 * ‖G j η - G₀ η‖ * ‖FourierTransform.fourier (χ : R3 → ℂ) η‖) atTop
                (𝓝 (‖η‖ ^ 2 * ‖G₀ η - G₀ η‖ * ‖FourierTransform.fourier (χ : R3 → ℂ) η‖)) :=
              (tendsto_const_nhds.mul (hG_lim.sub tendsto_const_nhds).norm).mul tendsto_const_nhds
            simpa only [sub_self, norm_zero, mul_zero, zero_mul] using h0
        have hRL := riemann_lebesgue_profile_kernel φ χ hr₀_pos s₀ (fun j => y (idx j)) hy_inf
        have htot : Tendsto (fun j => |W0Int (ψ (k (idx j))) (lam' (k (idx j))) (x' (k (idx j))) (τ' (k (idx j))) χ|) atTop (𝓝 0) := by
          have hsum_lim : Tendsto (fun j => (∫ η : R3, ‖η‖ ^ 2 * ‖G j η - G₀ η‖ * ‖FourierTransform.fourier (χ : R3 → ℂ) η‖) +
              |∫ η : R3, ‖η‖ ^ 2 * (schrodMult (-s₀) η * ((Real.sqrt r₀ * r₀⁻¹ ^ 3 : ℝ) : ℂ) *
                (Real.fourierChar (-inner ℝ (y (idx j)) η) • FourierTransform.fourier (φ : R3 → ℂ) (r₀⁻¹ • η)) *
                star (FourierTransform.fourier (χ : R3 → ℂ) η)).re|) atTop (𝓝 0) := by
            simpa only [add_zero, abs_zero] using hdiff_lim.add hRL.abs
          refine squeeze_zero (fun j => abs_nonneg _) (fun j => ?_) hsum_lim
          rw [hW_eq (idx j)]
          have hsub_le : ∀ a b : ℝ, |a| ≤ |a - b| + |b| := fun a b => by
            calc |a| = |(a - b) + b| := by ring_nf
              _ ≤ |a - b| + |b| := abs_add_le _ _
          refine (hsub_le _ (∫ η : R3, ‖η‖ ^ 2 *
            (schrodMult (-s₀) η * ((Real.sqrt r₀ * r₀⁻¹ ^ 3 : ℝ) : ℂ) *
              (Real.fourierChar (-inner ℝ (y (idx j)) η) • FourierTransform.fourier (φ : R3 → ℂ) (r₀⁻¹ • η)) *
              star (FourierTransform.fourier (χ : R3 → ℂ) η)).re)).trans ?_
          refine add_le_add ?_ le_rfl
          -- Bound |∫ A - ∫ B| ≤ ∫ ‖η‖^2 * ‖G j - G₀‖ * ‖F χ‖
          have hint_A : Integrable (fun η : R3 => ‖η‖ ^ 2 *
              (schrodMult (-(s (idx j))) η * ((Real.sqrt (r (idx j)) * (r (idx j))⁻¹ ^ 3 : ℝ) : ℂ) *
                (Real.fourierChar (-inner ℝ (y (idx j)) η) • FourierTransform.fourier (φ : R3 → ℂ) ((r (idx j))⁻¹ • η)) *
                star (FourierTransform.fourier (χ : R3 → ℂ) η)).re) volume := by
            refine (((FourierTransform.fourier χ).integrable_pow_mul volume 2).const_mul (Real.sqrt B * B ^ 3 * Cφ)).mono' ?_ (of_forall fun η => ?_)
            · simp_rw [hFφ, hFχ, Circle.smul_def, smul_eq_mul]
              exact ((continuous_norm.pow 2).mul (Complex.continuous_re.comp
                (((((continuous_schrodMult _).mul continuous_const).mul
                  ((contDiff_fourierChar_inner_inf _).continuous.mul
                    ((FourierTransform.fourier φ).continuous.comp (contDiff_const_smul_R3 _).continuous))).mul
                  (Complex.continuous_conj.comp (FourierTransform.fourier χ).continuous))))).aestronglyMeasurable
            · have hrj : 0 < r (idx j) := hr_pos (idx j)
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
              have hre := Complex.abs_re_le_norm (schrodMult (-(s (idx j))) η * ((Real.sqrt (r (idx j)) * (r (idx j))⁻¹ ^ 3 : ℝ) : ℂ) *
                (Real.fourierChar (-inner ℝ (y (idx j)) η) • FourierTransform.fourier (φ : R3 → ℂ) ((r (idx j))⁻¹ • η)) *
                star (FourierTransform.fourier (χ : R3 → ℂ) η))
              rw [norm_mul, norm_mul, norm_mul, norm_schrodMult, one_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos (mul_pos (Real.sqrt_pos.mpr hrj) (pow_pos (inv_pos.mpr hrj) 3)), Circle.smul_def, smul_eq_mul,
                norm_mul, norm_fourierChar_coe, one_mul, norm_star, hFφ, hFχ] at hre
              have h1 : Real.sqrt (r (idx j)) ≤ Real.sqrt B := Real.sqrt_le_sqrt (hr_le (idx j))
              have h2 : (r (idx j))⁻¹ ^ 3 ≤ B ^ 3 := pow_le_pow_left₀ (inv_pos.mpr hrj).le (hrinv_le (idx j)) 3
              have h3 : ‖(FourierTransform.fourier φ : SchwartzMap R3 ℂ) ((r (idx j))⁻¹ • η)‖ ≤ Cφ := by
                have h := hCφ ((r (idx j))⁻¹ • η); simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h; exact h
              have hle : Real.sqrt (r (idx j)) * (r (idx j))⁻¹ ^ 3 * ‖(FourierTransform.fourier φ : SchwartzMap R3 ℂ) ((r (idx j))⁻¹ • η)‖ ≤
                  Real.sqrt B * B ^ 3 * Cφ :=
                mul_le_mul (mul_le_mul h1 h2 (by positivity) (Real.sqrt_nonneg B)) h3 (norm_nonneg _) (by positivity)
              exact (mul_le_mul_of_nonneg_left (hre.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))) (sq_nonneg ‖η‖)).trans_eq (by ring)
          have hint_B : Integrable (fun η : R3 => ‖η‖ ^ 2 *
              (schrodMult (-s₀) η * ((Real.sqrt r₀ * r₀⁻¹ ^ 3 : ℝ) : ℂ) *
                (Real.fourierChar (-inner ℝ (y (idx j)) η) • FourierTransform.fourier (φ : R3 → ℂ) (r₀⁻¹ • η)) *
                star (FourierTransform.fourier (χ : R3 → ℂ) η)).re) volume := by
            refine (((FourierTransform.fourier χ).integrable_pow_mul volume 2).const_mul (Real.sqrt B * B ^ 3 * Cφ)).mono' ?_ (of_forall fun η => ?_)
            · simp_rw [hFφ, hFχ, Circle.smul_def, smul_eq_mul]
              exact ((continuous_norm.pow 2).mul (Complex.continuous_re.comp
                (((((continuous_schrodMult _).mul continuous_const).mul
                  ((contDiff_fourierChar_inner_inf _).continuous.mul
                    ((FourierTransform.fourier φ).continuous.comp (contDiff_const_smul_R3 _).continuous))).mul
                  (Complex.continuous_conj.comp (FourierTransform.fourier χ).continuous))))).aestronglyMeasurable
            · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
              have hre := Complex.abs_re_le_norm (schrodMult (-s₀) η * ((Real.sqrt r₀ * r₀⁻¹ ^ 3 : ℝ) : ℂ) *
                (Real.fourierChar (-inner ℝ (y (idx j)) η) • FourierTransform.fourier (φ : R3 → ℂ) (r₀⁻¹ • η)) *
                star (FourierTransform.fourier (χ : R3 → ℂ) η))
              rw [norm_mul, norm_mul, norm_mul, norm_schrodMult, one_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos (mul_pos (Real.sqrt_pos.mpr hr₀_pos) (pow_pos (inv_pos.mpr hr₀_pos) 3)), Circle.smul_def, smul_eq_mul,
                norm_mul, norm_fourierChar_coe, one_mul, norm_star, hFφ, hFχ] at hre
              have h1 : Real.sqrt r₀ ≤ Real.sqrt B := Real.sqrt_le_sqrt hr₀_mem.2
              have h2 : r₀⁻¹ ^ 3 ≤ B ^ 3 := pow_le_pow_left₀ (by positivity) ((inv_le_comm₀ hr₀_pos hB_pos).mpr hr₀_mem.1) 3
              have h3 : ‖(FourierTransform.fourier φ : SchwartzMap R3 ℂ) (r₀⁻¹ • η)‖ ≤ Cφ := by
                have h := hCφ (r₀⁻¹ • η); simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h; exact h
              have hle : Real.sqrt r₀ * r₀⁻¹ ^ 3 * ‖(FourierTransform.fourier φ : SchwartzMap R3 ℂ) (r₀⁻¹ • η)‖ ≤
                  Real.sqrt B * B ^ 3 * Cφ :=
                mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (norm_nonneg _) (by positivity)
              exact (mul_le_mul_of_nonneg_left (hre.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))) (sq_nonneg ‖η‖)).trans_eq (by ring)
          rw [← integral_sub hint_A hint_B]
          refine (norm_integral_le_integral_norm _).trans (integral_mono (hint_A.sub hint_B).norm ?_ fun η => ?_)
          · refine (((FourierTransform.fourier χ).integrable_pow_mul volume 2).const_mul (2 * Real.sqrt B * B ^ 3 * Cφ)).mono' ?_ (of_forall fun η => ?_)
            · have hcG : Continuous (G j) := by
                dsimp only [G]; simp_rw [hFφ]
                exact ((continuous_schrodMult _).mul continuous_const).mul
                  ((FourierTransform.fourier φ).continuous.comp (contDiff_const_smul_R3 _).continuous)
              have hcG0 : Continuous G₀ := by
                dsimp only [G₀]; simp_rw [hFφ]
                exact ((continuous_schrodMult _).mul continuous_const).mul
                  ((FourierTransform.fourier φ).continuous.comp (contDiff_const_smul_R3 _).continuous)
              simp_rw [hFχ]
              exact (((continuous_norm.pow 2).mul (hcG.sub hcG0).norm).mul (FourierTransform.fourier χ).continuous.norm).aestronglyMeasurable
            · rw [Real.norm_of_nonneg (by positivity), hFχ]
              have hGj_le : ‖G j η‖ ≤ Real.sqrt B * B ^ 3 * Cφ := by
                have hrj : 0 < r (idx j) := hr_pos (idx j)
                dsimp only [G]
                rw [norm_mul, norm_mul, norm_schrodMult, one_mul, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_pos (mul_pos (Real.sqrt_pos.mpr hrj) (pow_pos (inv_pos.mpr hrj) 3)), hFφ]
                have h1 := Real.sqrt_le_sqrt (hr_le (idx j))
                have h2 : (r (idx j))⁻¹ ^ 3 ≤ B ^ 3 := pow_le_pow_left₀ (inv_pos.mpr hrj).le (hrinv_le (idx j)) 3
                have h3 : ‖(FourierTransform.fourier φ : SchwartzMap R3 ℂ) ((r (idx j))⁻¹ • η)‖ ≤ Cφ := by
                  have h := hCφ ((r (idx j))⁻¹ • η); simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h; exact h
                exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (Real.sqrt_nonneg B)) h3 (norm_nonneg _) (by positivity)
              have hG0_le : ‖G₀ η‖ ≤ Real.sqrt B * B ^ 3 * Cφ := by
                dsimp only [G₀]
                rw [norm_mul, norm_mul, norm_schrodMult, one_mul, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_pos (by positivity), hFφ]
                have h1 := Real.sqrt_le_sqrt hr₀_mem.2
                have h2 := pow_le_pow_left₀ (by positivity) ((inv_le_comm₀ hr₀_pos hB_pos).mpr hr₀_mem.1) 3
                have h3 : ‖(FourierTransform.fourier φ : SchwartzMap R3 ℂ) (r₀⁻¹ • η)‖ ≤ Cφ := by
                  have h := hCφ (r₀⁻¹ • η); simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h; exact h
                exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (norm_nonneg _) (by positivity)
              have hsub : ‖G j η - G₀ η‖ ≤ 2 * Real.sqrt B * B ^ 3 * Cφ := by
                calc ‖G j η - G₀ η‖ ≤ ‖G j η‖ + ‖G₀ η‖ := norm_sub_le _ _
                  _ ≤ _ := by linarith only [hGj_le, hG0_le]
              have hmul := mul_le_mul_of_nonneg_left hsub (sq_nonneg ‖η‖)
              have hmul2 := mul_le_mul_of_nonneg_right hmul (norm_nonneg ((FourierTransform.fourier χ : SchwartzMap R3 ℂ) η))
              linarith only [hmul2]
          · dsimp only [Pi.sub_apply]; rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _), ← Complex.sub_re]
            have hfac : (schrodMult (-(s (idx j))) η * ((Real.sqrt (r (idx j)) * (r (idx j))⁻¹ ^ 3 : ℝ) : ℂ) *
                (Real.fourierChar (-inner ℝ (y (idx j)) η) • FourierTransform.fourier (φ : R3 → ℂ) ((r (idx j))⁻¹ • η)) *
                star (FourierTransform.fourier (χ : R3 → ℂ) η)) -
                (schrodMult (-s₀) η * ((Real.sqrt r₀ * r₀⁻¹ ^ 3 : ℝ) : ℂ) *
                (Real.fourierChar (-inner ℝ (y (idx j)) η) • FourierTransform.fourier (φ : R3 → ℂ) (r₀⁻¹ • η)) *
                star (FourierTransform.fourier (χ : R3 → ℂ) η)) =
                (G j η - G₀ η) * (Real.fourierChar (-inner ℝ (y (idx j)) η) : ℂ) *
                star (FourierTransform.fourier (χ : R3 → ℂ) η) := by
              dsimp only [G, G₀]; simp only [Circle.smul_def, smul_eq_mul]; ring
            rw [hfac]
            have hre := Complex.abs_re_le_norm ((G j η - G₀ η) * (Real.fourierChar (-inner ℝ (y (idx j)) η) : ℂ) *
              star (FourierTransform.fourier (χ : R3 → ℂ) η))
            rw [norm_mul, norm_mul, norm_fourierChar_coe, mul_one, norm_star] at hre
            have hmul := mul_le_mul_of_nonneg_left hre (sq_nonneg ‖η‖)
            linarith only [hmul]
        have hcontr := ge_of_tendsto' htot fun j => hk_ge (idx j)
        linarith only [hε₀, hcontr]
      · -- |s m| unbounded above -> dispersive estimate!
        push Not at hs_bdd
        set C_grad : ℝ := (1 / (4 * Real.pi ^ 2)) * ∑ j : Fin 3,
          (∫ z : R3, ‖fderiv ℝ (φ : R3 → ℂ) z (single j 1)‖) *
          (∫ z : R3, ‖fderiv ℝ (χ : R3 → ℂ) z (single j 1)‖)
        have hCg_nn : 0 ≤ C_grad := by
          dsimp only [C_grad]; refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => ?_)
          exact mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
        set M_s : ℝ := max 1 (((B * Real.sqrt B * (C_grad + 1) / ε₀) ^ (2 / 3 : ℝ)) / (4 * Real.pi) + 1)
        obtain ⟨m, hm⟩ := hs_bdd M_s
        have hs_pos : 0 < |s m| := lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_max_left _ _)) hm.le
        have hs_ne : s m ≠ 0 := abs_pos.mp hs_pos
        have hdisp := rescaled_inner_dispersive_bound φ χ (hr_pos m) hs_ne (y m)
        rw [← hW_eq m] at hdisp
        have hr_bd : (r m)⁻¹ * Real.sqrt (r m)⁻¹ ≤ B * Real.sqrt B :=
          mul_le_mul (hrinv_le m) (Real.sqrt_le_sqrt (hrinv_le m)) (Real.sqrt_nonneg _) hB_pos.le
        have hs_ge : ((B * Real.sqrt B * (C_grad + 1) / ε₀) ^ (2 / 3 : ℝ)) / (4 * Real.pi) < |s m| := by
          have h1 : ((B * Real.sqrt B * (C_grad + 1) / ε₀) ^ (2 / 3 : ℝ)) / (4 * Real.pi) + 1 ≤ M_s := le_max_right _ _
          linarith only [h1, hm]
        have h4pi : (B * Real.sqrt B * (C_grad + 1) / ε₀) ^ (2 / 3 : ℝ) < 4 * Real.pi * |s m| := by
          have h := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * Real.pi)).mp hs_ge
          linarith only [h]
        have hpow_lt : (4 * Real.pi * |s m|) ^ (-(3 / 2 : ℝ)) < ε₀ / (B * Real.sqrt B * (C_grad + 1)) := by
          have hA_pos : 0 < B * Real.sqrt B * (C_grad + 1) / ε₀ := by positivity
          have h1 : ((B * Real.sqrt B * (C_grad + 1) / ε₀) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) <
              (4 * Real.pi * |s m|) ^ (3 / 2 : ℝ) :=
            Real.rpow_lt_rpow (by positivity) h4pi (by norm_num)
          rw [← Real.rpow_mul hA_pos.le] at h1
          norm_num at h1
          rw [Real.rpow_neg (by positivity)]
          have h2 : ((4 * Real.pi * |s m|) ^ (3 / 2 : ℝ))⁻¹ < (B * Real.sqrt B * (C_grad + 1) / ε₀)⁻¹ :=
            inv_strictAnti₀ hA_pos h1
          rwa [inv_div] at h2
        have hle1 : (4 * Real.pi * |s m|) ^ (-(3 / 2 : ℝ)) * ((r m)⁻¹ * Real.sqrt (r m)⁻¹) * C_grad ≤
            (4 * Real.pi * |s m|) ^ (-(3 / 2 : ℝ)) * (B * Real.sqrt B * (C_grad + 1)) := by
          have h1 : ((r m)⁻¹ * Real.sqrt (r m)⁻¹) * C_grad ≤ B * Real.sqrt B * (C_grad + 1) :=
            mul_le_mul hr_bd (by linarith) hCg_nn (by positivity)
          have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.pi * |s m|) (-(3 / 2 : ℝ)))
          linarith only [h2]
        have hlt2 : (4 * Real.pi * |s m|) ^ (-(3 / 2 : ℝ)) * (B * Real.sqrt B * (C_grad + 1)) < ε₀ := by
          have h := mul_lt_mul_of_pos_right hpow_lt (by positivity : 0 < B * Real.sqrt B * (C_grad + 1))
          have hpos_d : (B * Real.sqrt B * (C_grad + 1) : ℝ) ≠ 0 := by positivity
          rw [div_mul_cancel₀ _ hpos_d] at h; exact h
        have hge_m := hk_ge m
        linarith only [hge_m, hdisp, hle1, hlt2]
    · -- (r m)⁻¹ unbounded above -> direct Fourier scaling bound with ξ = lam • η!
      push Not at hr_lo
      obtain ⟨Cχ, hCχ⟩ := (FourierTransform.fourier χ).decay' 0 0
      have hCχ_nn : 0 ≤ Cχ := by
        have h := hCχ 0; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h; exact le_trans (norm_nonneg _) h
      set Iφ : ℝ := ∫ η : R3, ‖η‖ ^ 2 * ‖(FourierTransform.fourier φ : SchwartzMap R3 ℂ) η‖
      have hIφ_nn : 0 ≤ Iφ := integral_nonneg fun _ => by positivity
      set M_r : ℝ := max 1 (((Cχ + 1) * (Iφ + 1) / ε₀) ^ 2 + 1)
      obtain ⟨m, hm⟩ := hr_lo M_r
      have hrinv_gt1 : 1 < (r m)⁻¹ := lt_of_le_of_lt (le_max_left _ _) hm
      have hrm_pos : 0 < r m := hr_pos m
      have hrm_lt1 : r m < 1 := (one_lt_inv₀ hrm_pos).mp hrinv_gt1
      -- Change variables η = r m • ζ in hW_eq m
      have hbound_m : |W0Int (ψ (k m)) (lam' (k m)) (x' (k m)) (τ' (k m)) χ| ≤
          (r m) ^ 2 * Real.sqrt (r m) * Cχ * Iφ := by
        rw [hW_eq m]
        have hFφ : ∀ ζ, FourierTransform.fourier (φ : R3 → ℂ) ζ = (FourierTransform.fourier φ : SchwartzMap R3 ℂ) ζ :=
          fun ζ => (congrFun (SchwartzMap.fourier_coe φ) ζ).symm
        have hFχ : ∀ η, FourierTransform.fourier (χ : R3 → ℂ) η = (FourierTransform.fourier χ : SchwartzMap R3 ℂ) η :=
          fun η => (congrFun (SchwartzMap.fourier_coe χ) η).symm
        have hint_rhs : Integrable (fun η : R3 => (Real.sqrt (r m) * (r m)⁻¹ ^ 3 * Cχ) *
            (‖η‖ ^ 2 * ‖(FourierTransform.fourier φ : SchwartzMap R3 ℂ) ((r m)⁻¹ • η)‖)) volume := by
          have h1 : Integrable (fun ζ : R3 => ‖ζ‖ ^ 2 * ‖(FourierTransform.fourier φ : SchwartzMap R3 ℂ) ζ‖) volume :=
            (FourierTransform.fourier φ).integrable_pow_mul volume 2
          have h2 : Integrable (fun η : R3 => ‖(r m)⁻¹ • η‖ ^ 2 * ‖(FourierTransform.fourier φ : SchwartzMap R3 ℂ) ((r m)⁻¹ • η)‖) volume :=
            h1.comp_smul (inv_ne_zero (hr_pos m).ne')
          have h3 : (fun η : R3 => (Real.sqrt (r m) * (r m)⁻¹ ^ 3 * Cχ) *
              (‖η‖ ^ 2 * ‖(FourierTransform.fourier φ : SchwartzMap R3 ℂ) ((r m)⁻¹ • η)‖)) =
              fun η => (Real.sqrt (r m) * (r m)⁻¹ * Cχ) *
                (‖(r m)⁻¹ • η‖ ^ 2 * ‖(FourierTransform.fourier φ : SchwartzMap R3 ℂ) ((r m)⁻¹ • η)‖) := by
            ext η; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hr_pos m)), mul_pow]; ring
          rw [h3]; exact h2.const_mul _
        have h1 : |∫ η : R3, ‖η‖ ^ 2 *
            (schrodMult (-(s m)) η * ((Real.sqrt (r m) * (r m)⁻¹ ^ 3 : ℝ) : ℂ) *
              (Real.fourierChar (-inner ℝ (y m) η) • FourierTransform.fourier (φ : R3 → ℂ) ((r m)⁻¹ • η)) *
              star (FourierTransform.fourier (χ : R3 → ℂ) η)).re| ≤
            ∫ η : R3, (Real.sqrt (r m) * (r m)⁻¹ ^ 3 * Cχ) *
              (‖η‖ ^ 2 * ‖(FourierTransform.fourier φ : SchwartzMap R3 ℂ) ((r m)⁻¹ • η)‖) := by
          have hmeas : AEStronglyMeasurable (fun η : R3 => ‖η‖ ^ 2 *
              (schrodMult (-(s m)) η * ((Real.sqrt (r m) * (r m)⁻¹ ^ 3 : ℝ) : ℂ) *
                (Real.fourierChar (-inner ℝ (y m) η) • FourierTransform.fourier (φ : R3 → ℂ) ((r m)⁻¹ • η)) *
                star (FourierTransform.fourier (χ : R3 → ℂ) η)).re) volume := by
            simp_rw [hFφ, hFχ, Circle.smul_def, smul_eq_mul]
            exact ((continuous_norm.pow 2).mul (Complex.continuous_re.comp
              (((((continuous_schrodMult _).mul continuous_const).mul
                ((contDiff_fourierChar_inner_inf _).continuous.mul
                  ((FourierTransform.fourier φ).continuous.comp (contDiff_const_smul_R3 _).continuous))).mul
                (Complex.continuous_conj.comp (FourierTransform.fourier χ).continuous))))).aestronglyMeasurable
          have hdom_pt : ∀ η : R3, ‖‖η‖ ^ 2 *
              (schrodMult (-(s m)) η * ((Real.sqrt (r m) * (r m)⁻¹ ^ 3 : ℝ) : ℂ) *
                (Real.fourierChar (-inner ℝ (y m) η) • FourierTransform.fourier (φ : R3 → ℂ) ((r m)⁻¹ • η)) *
                star (FourierTransform.fourier (χ : R3 → ℂ) η)).re‖ ≤
              (Real.sqrt (r m) * (r m)⁻¹ ^ 3 * Cχ) *
                (‖η‖ ^ 2 * ‖(FourierTransform.fourier φ : SchwartzMap R3 ℂ) ((r m)⁻¹ • η)‖) := fun η => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
            have hre := Complex.abs_re_le_norm (schrodMult (-(s m)) η * ((Real.sqrt (r m) * (r m)⁻¹ ^ 3 : ℝ) : ℂ) *
              (Real.fourierChar (-inner ℝ (y m) η) • FourierTransform.fourier (φ : R3 → ℂ) ((r m)⁻¹ • η)) *
              star (FourierTransform.fourier (χ : R3 → ℂ) η))
            rw [norm_mul, norm_mul, norm_mul, norm_schrodMult, one_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (by positivity : 0 < Real.sqrt (r m) * (r m)⁻¹ ^ 3), Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe,
              one_mul, norm_star, hFφ, hFχ] at hre
            have hχb : ‖(FourierTransform.fourier χ : SchwartzMap R3 ℂ) η‖ ≤ Cχ := by
              have h := hCχ η; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h; exact h
            have hle : Real.sqrt (r m) * (r m)⁻¹ ^ 3 * ‖(FourierTransform.fourier φ : SchwartzMap R3 ℂ) ((r m)⁻¹ • η)‖ *
                ‖(FourierTransform.fourier χ : SchwartzMap R3 ℂ) η‖ ≤
                Real.sqrt (r m) * (r m)⁻¹ ^ 3 * ‖(FourierTransform.fourier φ : SchwartzMap R3 ℂ) ((r m)⁻¹ • η)‖ * Cχ :=
              mul_le_mul_of_nonneg_left hχb (by positivity)
            exact (mul_le_mul_of_nonneg_left (hre.trans hle) (sq_nonneg ‖η‖)).trans_eq (by ring)
          have hint_lhs := hint_rhs.mono' hmeas (of_forall hdom_pt)
          exact (norm_integral_le_integral_norm _).trans (integral_mono hint_lhs.norm hint_rhs hdom_pt)
        refine h1.trans_eq ?_
        have h3 : (fun η : R3 => (Real.sqrt (r m) * (r m)⁻¹ ^ 3 * Cχ) *
            (‖η‖ ^ 2 * ‖(FourierTransform.fourier φ : SchwartzMap R3 ℂ) ((r m)⁻¹ • η)‖)) =
            fun η => (Real.sqrt (r m) * (r m)⁻¹ * Cχ) *
              (‖(r m)⁻¹ • η‖ ^ 2 * ‖(FourierTransform.fourier φ : SchwartzMap R3 ℂ) ((r m)⁻¹ • η)‖) := by
          ext η; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hr_pos m)), mul_pow]; ring
        rw [h3, integral_const_mul,
          Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure R3))
            (f := fun ζ : R3 => ‖ζ‖ ^ 2 * ‖(FourierTransform.fourier φ : SchwartzMap R3 ℂ) ζ‖)
            (r m)⁻¹ (hR := (inv_pos.mpr hrm_pos).le),
          finrank_R3_lp, inv_pow, inv_inv, smul_eq_mul]
        dsimp only [Iφ]; field_simp [hrm_pos.ne']
      have hsmall : (r m) ^ 2 * Real.sqrt (r m) * Cχ * Iφ < ε₀ := by
        have h1 : ((Cχ + 1) * (Iφ + 1) / ε₀) ^ 2 < (r m)⁻¹ := by
          have : ((Cχ + 1) * (Iφ + 1) / ε₀) ^ 2 + 1 ≤ M_r := le_max_right _ _
          linarith only [this, hm]
        have h2 : (Cχ + 1) * (Iφ + 1) / ε₀ < Real.sqrt (r m)⁻¹ := by
          have hs := Real.sqrt_lt_sqrt (by positivity) h1
          rwa [Real.sqrt_sq (by positivity)] at hs
        have h3 : Real.sqrt (r m) * ((Cχ + 1) * (Iφ + 1)) < ε₀ := by
          rw [Real.sqrt_inv] at h2
          have hmul := mul_lt_mul_of_pos_left h2 (Real.sqrt_pos.mpr hrm_pos)
          rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr hrm_pos).ne'] at hmul
          have hdiv : Real.sqrt (r m) * ((Cχ + 1) * (Iφ + 1)) / ε₀ < 1 := by
            have : Real.sqrt (r m) * ((Cχ + 1) * (Iφ + 1) / ε₀) = Real.sqrt (r m) * ((Cχ + 1) * (Iφ + 1)) / ε₀ := by ring
            rw [← this]; exact hmul
          exact (div_lt_one hε₀).mp hdiv
        have hr2 : (r m) ^ 2 ≤ 1 := by nlinarith [hr_pos m, hrm_lt1]
        have hle : (r m) ^ 2 * Real.sqrt (r m) * Cχ * Iφ ≤ Real.sqrt (r m) * ((Cχ + 1) * (Iφ + 1)) := by
          have hCI : Cχ * Iφ ≤ (Cχ + 1) * (Iφ + 1) := by nlinarith
          have hstep := mul_le_mul hr2 hCI (by positivity) zero_le_one
          have hstep2 := mul_le_mul_of_nonneg_left hstep (Real.sqrt_nonneg (r m))
          linarith only [hstep2]
        exact lt_of_le_of_lt hle h3
      linarith only [hk_ge m, hbound_m, hsmall]
  · -- r m unbounded above -> direct Fourier bound in η!
    push Not at hr_hi
    obtain ⟨Cφ, hCφ⟩ := (FourierTransform.fourier φ).decay' 0 0
    have hCφ_nn : 0 ≤ Cφ := by
      have h := hCφ 0; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h; exact le_trans (norm_nonneg _) h
    set Iχ : ℝ := ∫ η : R3, ‖η‖ ^ 2 * ‖(FourierTransform.fourier χ : SchwartzMap R3 ℂ) η‖
    have hIχ_nn : 0 ≤ Iχ := integral_nonneg fun _ => by positivity
    set M_r : ℝ := max 1 (((Cφ + 1) * (Iχ + 1) / ε₀) ^ 2 + 1)
    obtain ⟨m, hm⟩ := hr_hi M_r
    have hrm_pos : 0 < r m := hr_pos m
    have hr_gt1 : 1 < r m := lt_of_le_of_lt (le_max_left _ _) hm
    have hFφ : ∀ ζ, FourierTransform.fourier (φ : R3 → ℂ) ζ = (FourierTransform.fourier φ : SchwartzMap R3 ℂ) ζ :=
      fun ζ => (congrFun (SchwartzMap.fourier_coe φ) ζ).symm
    have hFχ : ∀ η, FourierTransform.fourier (χ : R3 → ℂ) η = (FourierTransform.fourier χ : SchwartzMap R3 ℂ) η :=
      fun η => (congrFun (SchwartzMap.fourier_coe χ) η).symm
    have hbound_m : |W0Int (ψ (k m)) (lam' (k m)) (x' (k m)) (τ' (k m)) χ| ≤
        Real.sqrt (r m) * (r m)⁻¹ ^ 3 * Cφ * Iχ := by
      rw [hW_eq m]
      have hint_rhs : Integrable (fun η : R3 => (Real.sqrt (r m) * (r m)⁻¹ ^ 3 * Cφ) *
          (‖η‖ ^ 2 * ‖(FourierTransform.fourier χ : SchwartzMap R3 ℂ) η‖)) volume :=
        ((FourierTransform.fourier χ).integrable_pow_mul volume 2).const_mul _
      have hmeas : AEStronglyMeasurable (fun η : R3 => ‖η‖ ^ 2 *
          (schrodMult (-(s m)) η * ((Real.sqrt (r m) * (r m)⁻¹ ^ 3 : ℝ) : ℂ) *
            (Real.fourierChar (-inner ℝ (y m) η) • FourierTransform.fourier (φ : R3 → ℂ) ((r m)⁻¹ • η)) *
            star (FourierTransform.fourier (χ : R3 → ℂ) η)).re) volume := by
        simp_rw [hFφ, hFχ, Circle.smul_def, smul_eq_mul]
        exact ((continuous_norm.pow 2).mul (Complex.continuous_re.comp
          (((((continuous_schrodMult _).mul continuous_const).mul
            ((contDiff_fourierChar_inner_inf _).continuous.mul
              ((FourierTransform.fourier φ).continuous.comp (contDiff_const_smul_R3 _).continuous))).mul
            (Complex.continuous_conj.comp (FourierTransform.fourier χ).continuous))))).aestronglyMeasurable
      have hdom_pt : ∀ η : R3, ‖‖η‖ ^ 2 *
          (schrodMult (-(s m)) η * ((Real.sqrt (r m) * (r m)⁻¹ ^ 3 : ℝ) : ℂ) *
            (Real.fourierChar (-inner ℝ (y m) η) • FourierTransform.fourier (φ : R3 → ℂ) ((r m)⁻¹ • η)) *
            star (FourierTransform.fourier (χ : R3 → ℂ) η)).re‖ ≤
          (Real.sqrt (r m) * (r m)⁻¹ ^ 3 * Cφ) *
            (‖η‖ ^ 2 * ‖(FourierTransform.fourier χ : SchwartzMap R3 ℂ) η‖) := fun η => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        have hre := Complex.abs_re_le_norm (schrodMult (-(s m)) η * ((Real.sqrt (r m) * (r m)⁻¹ ^ 3 : ℝ) : ℂ) *
          (Real.fourierChar (-inner ℝ (y m) η) • FourierTransform.fourier (φ : R3 → ℂ) ((r m)⁻¹ • η)) *
          star (FourierTransform.fourier (χ : R3 → ℂ) η))
        rw [norm_mul, norm_mul, norm_mul, norm_schrodMult, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity : 0 < Real.sqrt (r m) * (r m)⁻¹ ^ 3), Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe,
          one_mul, norm_star, hFφ, hFχ] at hre
        have hφb : ‖(FourierTransform.fourier φ : SchwartzMap R3 ℂ) ((r m)⁻¹ • η)‖ ≤ Cφ := by
          have h := hCφ ((r m)⁻¹ • η); simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h; exact h
        have hle : Real.sqrt (r m) * (r m)⁻¹ ^ 3 * ‖(FourierTransform.fourier φ : SchwartzMap R3 ℂ) ((r m)⁻¹ • η)‖ *
            ‖(FourierTransform.fourier χ : SchwartzMap R3 ℂ) η‖ ≤
            Real.sqrt (r m) * (r m)⁻¹ ^ 3 * Cφ * ‖(FourierTransform.fourier χ : SchwartzMap R3 ℂ) η‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφb (by positivity)) (norm_nonneg _)
        exact (mul_le_mul_of_nonneg_left (hre.trans hle) (sq_nonneg ‖η‖)).trans_eq (by ring)
      have hint_lhs := hint_rhs.mono' hmeas (of_forall hdom_pt)
      have h1 := (norm_integral_le_integral_norm _).trans (integral_mono hint_lhs.norm hint_rhs hdom_pt)
      rw [integral_const_mul] at h1
      exact h1
    have hsmall : Real.sqrt (r m) * (r m)⁻¹ ^ 3 * Cφ * Iχ < ε₀ := by
      have h1 : ((Cφ + 1) * (Iχ + 1) / ε₀) ^ 2 < r m := by
        have : ((Cφ + 1) * (Iχ + 1) / ε₀) ^ 2 + 1 ≤ M_r := le_max_right _ _
        linarith only [this, hm]
      have h2 : (Cφ + 1) * (Iχ + 1) / ε₀ < Real.sqrt (r m) := by
        have hs := Real.sqrt_lt_sqrt (by positivity) h1
        rwa [Real.sqrt_sq (by positivity)] at hs
      have h3 : (Real.sqrt (r m))⁻¹ * ((Cφ + 1) * (Iχ + 1)) < ε₀ := by
        have hmul := mul_lt_mul_of_pos_left h2 (inv_pos.mpr (Real.sqrt_pos.mpr hrm_pos))
        rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr hrm_pos).ne'] at hmul
        have hdiv : (Real.sqrt (r m))⁻¹ * ((Cφ + 1) * (Iχ + 1)) / ε₀ < 1 := by
          have : (Real.sqrt (r m))⁻¹ * ((Cφ + 1) * (Iχ + 1) / ε₀) = (Real.sqrt (r m))⁻¹ * ((Cφ + 1) * (Iχ + 1)) / ε₀ := by ring
          rw [← this]; exact hmul
        exact (div_lt_one hε₀).mp hdiv
      have hcoef : Real.sqrt (r m) * (r m)⁻¹ ^ 3 ≤ (Real.sqrt (r m))⁻¹ := by
        have hsq : Real.sqrt (r m) ^ 2 = r m := Real.sq_sqrt (hr_pos m).le
        have hsr : Real.sqrt (r m) ≠ 0 := (Real.sqrt_pos.mpr (hr_pos m)).ne'
        have hinv : (r m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr_gt1.le
        have h2 : Real.sqrt (r m) * (r m)⁻¹ ^ 3 = (Real.sqrt (r m))⁻¹ * ((r m)⁻¹ ^ 2) := by
          field_simp [(hr_pos m).ne', hsr]; rw [hsq]
        rw [h2]
        have : (r m)⁻¹ ^ 2 ≤ 1 := by nlinarith [inv_pos.mpr (hr_pos m), hinv]
        have hmul := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ (Real.sqrt (r m))⁻¹)
        linarith only [hmul]
      have hCI : Cφ * Iχ ≤ (Cφ + 1) * (Iχ + 1) := by nlinarith
      have hle := mul_le_mul hcoef hCI (by positivity) (by positivity)
      linarith only [hle, h3]
    linarith only [hk_ge m, hbound_m, hsmall]

-- Conjunct 1: Automatic frame orthogonality and weak-zero preservation

-- Bounded weak-zero predicate WbdSeq

def WbdSeq (r : ℕ → SchwartzMap R3 ℂ) (lam : ℕ → ℝ) (x : ℕ → R3) (τ : ℕ → ℝ) (ρ : ℝ) : Prop :=
  ∃ ρ' < ρ, ∀ χ : SchwartzMap R3 ℂ, ∃ N₀, ∀ n ≥ N₀,
    |W0Int (r n) (lam n) (x n) (τ n) χ| ≤ ρ' * Real.sqrt (h1NormSq χ)

lemma W0Int_eq_zero_of_h1NormSq_zero (r χ : SchwartzMap R3 ℂ) {lam : ℝ} (hlam : 0 < lam)
    (x : R3) (τ : ℝ) (h0 : h1NormSq χ = 0) :
    W0Int r lam x τ χ = 0 := by
  have hFχ_zero : ∀ ξ : R3, ξ ≠ 0 → FourierTransform.fourier (χ : R3 → ℂ) ξ = 0 := by
    have hF : ∀ ξ, FourierTransform.fourier (χ : R3 → ℂ) ξ = (FourierTransform.fourier χ : SchwartzMap R3 ℂ) ξ :=
      fun ξ => (congrFun (SchwartzMap.fourier_coe χ) ξ).symm
    have hcont : Continuous (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (χ : R3 → ℂ) ξ‖ ^ 2) := by
      simp_rw [hF]; exact (continuous_norm.pow 2).mul ((FourierTransform.fourier χ).continuous.norm.pow 2)
    have hae : (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (χ : R3 → ℂ) ξ‖ ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => by positivity) (freq_kin_integrable χ)).mp h0
    have hall : ∀ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (χ : R3 → ℂ) ξ‖ ^ 2 = 0 := by
      intro ξ
      have heq : (fun η : R3 => ‖η‖ ^ 2 * ‖FourierTransform.fourier (χ : R3 → ℂ) η‖ ^ 2) = fun _ => (0 : ℝ) :=
        Measure.eq_of_ae_eq hae hcont continuous_const
      exact congrFun heq ξ
    intro ξ hξ
    have h1 := hall ξ
    have h2 : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)
    have h3 : ‖FourierTransform.fourier (χ : R3 → ℂ) ξ‖ ^ 2 = 0 := (mul_eq_zero.mp h1).resolve_left h2
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h3)
  obtain ⟨χ_sc, hχ_sc⟩ := schwartz_rescale_translate χ hlam x
  have hχ_eq : (fun z => ((Real.sqrt lam : ℝ) : ℂ) * χ (lam • (z - x))) = (χ_sc : R3 → ℂ) :=
    funext fun z => (hχ_sc z).symm
  unfold W0Int
  rw [hχ_eq]
  have hpt : (fun ξ : R3 => ‖ξ‖ ^ 2 * (Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
      FourierTransform.fourier (r : R3 → ℂ) ξ * star (FourierTransform.fourier (χ_sc : R3 → ℂ) ξ)).re) =
      fun _ => (0 : ℝ) := by
    ext ξ
    by_cases hξ : ξ = 0
    · subst hξ; simp
    · rw [fourier_rescale_translate χ χ_sc hlam x hχ_sc ξ]
      have hne : lam⁻¹ • ξ ≠ 0 := smul_ne_zero (inv_ne_zero hlam.ne') hξ
      rw [hFχ_zero (lam⁻¹ • ξ) hne, smul_zero, mul_zero, star_zero, mul_zero, Complex.zero_re, mul_zero]
  rw [hpt, integral_zero]

-- Conjunct 1: Automatic frame orthogonality and Wbd preservation

set_option maxHeartbeats 800000 in
lemma keraani_h2_conj1 (E_b η : ℝ) (hEb : 0 < E_b) (hη : 0 < η)
    (g ψ : ℕ → SchwartzMap R3 ℂ) (φ : SchwartzMap R3 ℂ)
    (lam lam' : ℕ → ℝ) (x x' : ℕ → R3) (τ τ' : ℕ → ℝ)
    (hgE : ∀ n, NLSCritical.energy (g n) ≤ E_b)
    (hψ : ∀ n, 0 < lam n ∧ ∀ y, (ψ n : R3 → ℂ) y =
      Ufree (-(τ n)) (fun z => ((Real.sqrt (lam n) : ℝ) : ℂ) * φ (lam n • (z - x n))) y)
    (hφ_lb : η ≤ h1NormSq φ)
    (hlam' : ∀ n, 0 < lam' n)
    (hW_rem : WbdSeq (fun n => g n - ψ n) lam x τ (Real.sqrt η / 4))
    (hW_g : WbdSeq g lam' x' τ' (Real.sqrt η / 4)) :
    OrthPair lam lam' x x' τ τ' ∧ WbdSeq (fun n => g n - ψ n) lam' x' τ' (Real.sqrt η / 4) := by
  have horth : OrthPair lam lam' x x' τ τ' := by
    by_contra hnot
    unfold OrthPair at hnot; push Not at hnot
    obtain ⟨M₀, hfreq⟩ := hnot
    set M : ℝ := max M₀ 1
    have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hf : ∃ᶠ n in atTop,
        lam n / lam' n + lam' n / lam n + lam n * lam' n * |τ n - τ' n| +
          Real.sqrt (lam n * lam' n) * ‖x n - x' n‖ ≤ M := by
      rw [Filter.frequently_atTop]; intro N
      obtain ⟨n, hn, hlt⟩ := hfreq N
      exact ⟨n, hn, le_trans hlt.le (le_max_left _ _)⟩
    obtain ⟨k, hk_mono, hk_bdd⟩ := exists_subseq_of_frequently hf
    let r : ℕ → ℝ := fun m => lam (k m) / lam' (k m)
    let s : ℕ → ℝ := fun m => lam' (k m) ^ 2 * (τ (k m) - τ' (k m))
    let y : ℕ → R3 := fun m => lam' (k m) • (x (k m) - x' (k m))
    have hr_pos : ∀ m, 0 < r m := fun m => div_pos (hψ (k m)).1 (hlam' (k m))
    have hr_mem : ∀ m, r m ∈ Icc M⁻¹ M := fun m => by
      have hD := hk_bdd m
      have h1 : 0 ≤ lam (k m) * lam' (k m) * |τ (k m) - τ' (k m)| := by
        have := (hψ (k m)).1; have := hlam' (k m); positivity
      have h2 : 0 ≤ Real.sqrt (lam (k m) * lam' (k m)) * ‖x (k m) - x' (k m)‖ := by positivity
      have h3 : r m ≤ M := by
        have : 0 ≤ lam' (k m) / lam (k m) := div_nonneg (hlam' (k m)).le (hψ (k m)).1.le
        dsimp only [r]; linarith only [hD, h1, h2, this]
      have h4 : (r m)⁻¹ ≤ M := by
        have : (r m)⁻¹ = lam' (k m) / lam (k m) := by dsimp only [r]; rw [inv_div]
        rw [this]; linarith only [hD, h1, h2, hr_pos m]
      exact ⟨(inv_le_comm₀ (hr_pos m) hM_pos).mp h4, h3⟩
    have hs_mem : ∀ m, s m ∈ Icc (-(M ^ 2)) (M ^ 2) := fun m => by
      have hD := hk_bdd m
      have h1 : lam (k m) * lam' (k m) * |τ (k m) - τ' (k m)| ≤ M := by
        have : 0 ≤ lam (k m) / lam' (k m) := (hr_pos m).le
        have : 0 ≤ lam' (k m) / lam (k m) := div_nonneg (hlam' (k m)).le (hψ (k m)).1.le
        have : 0 ≤ Real.sqrt (lam (k m) * lam' (k m)) * ‖x (k m) - x' (k m)‖ := by positivity
        linarith only [hD, ‹0 ≤ lam (k m) / lam' (k m)›, ‹0 ≤ lam' (k m) / lam (k m)›,
          ‹0 ≤ Real.sqrt (lam (k m) * lam' (k m)) * ‖x (k m) - x' (k m)‖›]
      have hs_eq : |s m| = (r m)⁻¹ * (lam (k m) * lam' (k m) * |τ (k m) - τ' (k m)|) := by
        dsimp only [r, s]; rw [abs_mul, abs_of_pos (sq_pos_of_pos (hlam' (k m)))]
        field_simp [(hψ (k m)).1.ne', (hlam' (k m)).ne']
      have hrinv : (r m)⁻¹ ≤ M := (inv_le_comm₀ (hr_pos m) hM_pos).mpr (hr_mem m).1
      rw [mem_Icc, ← abs_le, hs_eq]
      calc (r m)⁻¹ * (lam (k m) * lam' (k m) * |τ (k m) - τ' (k m)|) ≤ M * M :=
            mul_le_mul hrinv h1 (by have := (hψ (k m)).1; have := hlam' (k m); positivity) hM_pos.le
        _ = M ^ 2 := by ring
    have hy_mem : ∀ m, y m ∈ Metric.closedBall (0 : R3) (Real.sqrt M * M) := fun m => by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hD := hk_bdd m
      have h1 : Real.sqrt (lam (k m) * lam' (k m)) * ‖x (k m) - x' (k m)‖ ≤ M := by
        have : 0 ≤ lam (k m) / lam' (k m) := (hr_pos m).le
        have : 0 ≤ lam' (k m) / lam (k m) := div_nonneg (hlam' (k m)).le (hψ (k m)).1.le
        have : 0 ≤ lam (k m) * lam' (k m) * |τ (k m) - τ' (k m)| := by
          have := (hψ (k m)).1; have := hlam' (k m); positivity
        linarith only [hD, ‹0 ≤ lam (k m) / lam' (k m)›, ‹0 ≤ lam' (k m) / lam (k m)›,
          ‹0 ≤ lam (k m) * lam' (k m) * |τ (k m) - τ' (k m)|›]
      have hy_eq : ‖y m‖ = Real.sqrt (r m)⁻¹ * (Real.sqrt (lam (k m) * lam' (k m)) * ‖x (k m) - x' (k m)‖) := by
        dsimp only [y]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hlam' (k m))]
        rw [← mul_assoc]
        congr 1
        have hl1 := (hψ (k m)).1; have hl2 := hlam' (k m)
        rw [← Real.sqrt_sq hl2.le, ← Real.sqrt_mul (inv_pos.mpr (hr_pos m)).le]
        congr 1; dsimp only [r]; field_simp [hl1.ne', hl2.ne']; exact (Real.sqrt_sq hl2.le).symm
      rw [hy_eq]
      have hrinv : (r m)⁻¹ ≤ M := (inv_le_comm₀ (hr_pos m) hM_pos).mpr (hr_mem m).1
      exact mul_le_mul (Real.sqrt_le_sqrt hrinv) h1 (by positivity) (Real.sqrt_nonneg M)
    obtain ⟨r₀, hr₀_mem, k₁, hk₁_mono, hr_lim⟩ := isCompact_Icc.tendsto_subseq hr_mem
    obtain ⟨s₀, _hs₀_mem, k₂, hk₂_mono, hs_lim⟩ := isCompact_Icc.tendsto_subseq (fun j => hs_mem (k₁ j))
    obtain ⟨y₀, _hy₀_mem, k₃, hk₃_mono, hy_lim⟩ :=
      (isCompact_closedBall (0 : R3) (Real.sqrt M * M)).tendsto_subseq (fun j => hy_mem (k₁ (k₂ j)))
    let idx : ℕ → ℕ := fun j => k₁ (k₂ (k₃ j))
    have hidx_mono : StrictMono idx := hk₁_mono.comp (hk₂_mono.comp hk₃_mono)
    have hkidx_mono : StrictMono (fun j => k (idx j)) := hk_mono.comp hidx_mono
    have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (inv_pos.mpr hM_pos) hr₀_mem.1
    have hr_lim' : Tendsto (fun j => r (idx j)) atTop (𝓝 r₀) :=
      hr_lim.comp (hk₂_mono.comp hk₃_mono).tendsto_atTop
    have hs_lim' : Tendsto (fun j => s (idx j)) atTop (𝓝 s₀) := hs_lim.comp hk₃_mono.tendsto_atTop
    have hy_lim' : Tendsto (fun j => y (idx j)) atTop (𝓝 y₀) := hy_lim
    have hφ_pos : 0 < h1NormSq φ := lt_of_lt_of_le hη hφ_lb
    -- Construct compactly supported Fourier approximation φ* of H₀
    let H₀ : R3 → ℂ := fun η =>
      schrodMult (-s₀) η * ((Real.sqrt r₀ * r₀⁻¹ ^ 3 : ℝ) : ℂ) *
        (Real.fourierChar (-inner ℝ y₀ η) • FourierTransform.fourier (φ : R3 → ℂ) (r₀⁻¹ • η))
    have hFφ : ∀ ζ, FourierTransform.fourier (φ : R3 → ℂ) ζ = (FourierTransform.fourier φ : SchwartzMap R3 ℂ) ζ :=
      fun ζ => (congrFun (SchwartzMap.fourier_coe φ) ζ).symm
    have hH₀_cd : ContDiff ℝ (⊤ : ℕ∞) H₀ := by
      dsimp only [H₀]; simp_rw [hFφ, Circle.smul_def, smul_eq_mul]
      exact ((contDiff_schrodMult_inf (-s₀)).mul contDiff_const).mul
        ((contDiff_fourierChar_inner_inf y₀).mul ((FourierTransform.fourier φ).smooth'.comp (contDiff_const_smul_R3 r₀⁻¹)))
    have hH₀_kin_pt : (fun η : R3 => ‖η‖ ^ 2 * ‖H₀ η‖ ^ 2) =
        fun η => (r₀ ^ (-3 : ℤ) : ℝ) * (‖r₀⁻¹ • η‖ ^ 2 * ‖FourierTransform.fourier (φ : R3 → ℂ) (r₀⁻¹ • η)‖ ^ 2) := by
      ext η; dsimp only [H₀]
      rw [norm_mul, norm_mul, norm_schrodMult, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity), Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul,
        norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr₀_pos), mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt hr₀_pos.le, zpow_neg, zpow_ofNat]
      field_simp [hr₀_pos.ne']
    have hH₀_kin : Integrable (fun η : R3 => ‖η‖ ^ 2 * ‖H₀ η‖ ^ 2) volume := by
      rw [hH₀_kin_pt]
      exact ((freq_kin_integrable φ).comp_smul (inv_ne_zero hr₀_pos.ne')).const_mul _
    have hH₀_normSq : ∫ η : R3, ‖η‖ ^ 2 * ‖H₀ η‖ ^ 2 = h1NormSq φ := by
      rw [hH₀_kin_pt, integral_const_mul,
        Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure R3))
          (f := fun ζ : R3 => ‖ζ‖ ^ 2 * ‖FourierTransform.fourier (φ : R3 → ℂ) ζ‖ ^ 2)
          r₀⁻¹ (hR := (inv_pos.mpr hr₀_pos).le),
        finrank_R3_lp, inv_pow, inv_inv, smul_eq_mul, zpow_neg, zpow_ofNat]
      unfold h1NormSq; field_simp [hr₀_pos.ne']
    -- Pick R > 0 so ∫_{‖η‖ ≥ R} ‖η‖^2 ‖H₀ η‖^2 < (h1NormSq φ)^2 / (32 * (E_b + 1))
    set δ_tgt : ℝ := (h1NormSq φ) ^ 2 / (32 * (E_b + 1))
    have hδ_pos : 0 < δ_tgt := by positivity
    have htail : Tendsto (fun R : ℝ => ∫ η : R3, Set.indicator {η : R3 | R ≤ ‖η‖} (fun η => ‖η‖ ^ 2 * ‖H₀ η‖ ^ 2) η) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _η : R3, (0 : ℝ) by simp]
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun η => ‖η‖ ^ 2 * ‖H₀ η‖ ^ 2) ?_ ?_ hH₀_kin ?_
      · exact Eventually.of_forall fun R =>
          hH₀_kin.aestronglyMeasurable.indicator (isClosed_le continuous_const continuous_norm).measurableSet
      · exact Eventually.of_forall fun R => of_forall fun η => by
          rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _)]
          by_cases h : η ∈ {η : R3 | R ≤ ‖η‖} <;> simp [h]; positivity
      · exact of_forall fun η => tendsto_const_nhds.congr' (by
          filter_upwards [Filter.eventually_gt_atTop ‖η‖] with R hR
          rw [Set.indicator_of_notMem]; simp only [Set.mem_setOf_eq, not_le]; exact hR)
    rw [Metric.tendsto_atTop] at htail
    obtain ⟨R₀, hR₀⟩ := htail δ_tgt hδ_pos
    set R : ℝ := max R₀ 1
    have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hR_tail : ∫ η : R3, Set.indicator {η : R3 | R ≤ ‖η‖} (fun η => ‖η‖ ^ 2 * ‖H₀ η‖ ^ 2) η < δ_tgt := by
      have h1 := hR₀ R (le_max_left _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ =>
        Set.indicator_nonneg (fun _ _ => by positivity) _)] at h1
      exact h1
    let b : ContDiffBump (0 : R3) := ⟨R, 2 * R, hR_pos, by linarith⟩
    let Fstar_fun : R3 → ℂ := fun η => ((b η : ℝ) : ℂ) * H₀ η
    have hFs_supp : HasCompactSupport Fstar_fun := (b.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
    have hFs_cd : ContDiff ℝ (⊤ : ℕ∞) Fstar_fun := (Complex.ofRealCLM.contDiff.comp b.contDiff).mul hH₀_cd
    let Fstar : SchwartzMap R3 ℂ := hFs_supp.toSchwartzMap hFs_cd
    let φstar : SchwartzMap R3 ℂ := FourierTransform.fourierInv Fstar
    have hF_φstar : ∀ η : R3, FourierTransform.fourier (φstar : R3 → ℂ) η = Fstar_fun η := fun η => by
      have h1 := congrFun (SchwartzMap.fourier_coe φstar) η
      rw [← h1]
      exact congrFun (congrArg DFunLike.coe (FourierInvPair.fourier_fourierInv_eq Fstar)) η
    have hφstar_le : h1NormSq φstar ≤ h1NormSq φ := by
      rw [← hH₀_normSq]; unfold h1NormSq
      refine integral_mono (freq_kin_integrable φstar) hH₀_kin fun η => ?_
      rw [hF_φstar η]; dsimp only [Fstar_fun]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (b.nonneg' η), mul_pow]
      have hb1 : (b η) ^ 2 ≤ 1 := by nlinarith [b.nonneg' η, b.le_one (x := η)]
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb1 (sq_nonneg ‖η‖)) (sq_nonneg ‖H₀ η‖)
      linarith only [hmul]
    -- Bound ∫ η, ‖η‖^2 * ‖H₀ η - Fstar_fun η‖^2 < δ_tgt
    have hH₀_diff_lt : ∫ η : R3, ‖η‖ ^ 2 * ‖H₀ η - Fstar_fun η‖ ^ 2 < δ_tgt := by
      have hint_d : Integrable (fun η : R3 => ‖η‖ ^ 2 * ‖H₀ η - Fstar_fun η‖ ^ 2) volume := by
        refine hH₀_kin.mono' (((continuous_norm.pow 2).mul ((hH₀_cd.continuous.sub hFs_cd.continuous).norm.pow 2)).aestronglyMeasurable)
          (of_forall fun η => ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        dsimp only [Fstar_fun]
        have hf : H₀ η - ((b η : ℝ) : ℂ) * H₀ η = (((1 - b η : ℝ) : ℂ)) * H₀ η := by
          rw [Complex.ofReal_sub, Complex.ofReal_one]; ring
        rw [hf, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr b.le_one), mul_pow]
        have hb1 : (1 - b η) ^ 2 ≤ 1 := by nlinarith [b.nonneg' η, b.le_one (x := η)]
        have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb1 (sq_nonneg ‖η‖)) (sq_nonneg ‖H₀ η‖)
        linarith only [hmul]
      have hint_ind : Integrable ({η : R3 | R ≤ ‖η‖}.indicator fun η => ‖η‖ ^ 2 * ‖H₀ η‖ ^ 2) volume :=
        hH₀_kin.indicator (isClosed_le continuous_const continuous_norm).measurableSet
      refine lt_of_le_of_lt (integral_mono hint_d hint_ind fun η => ?_) hR_tail
      dsimp only [Fstar_fun]
      have hf : H₀ η - ((b η : ℝ) : ℂ) * H₀ η = (((1 - b η : ℝ) : ℂ)) * H₀ η := by
        rw [Complex.ofReal_sub, Complex.ofReal_one]; ring
      rw [hf, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr b.le_one), mul_pow]
      by_cases hR : R ≤ ‖η‖
      · rw [Set.indicator_of_mem (show η ∈ {η : R3 | R ≤ ‖η‖} from hR)]
        have hb1 : (1 - b η) ^ 2 ≤ 1 := by nlinarith [b.nonneg' η, b.le_one (x := η)]
        have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb1 (sq_nonneg ‖η‖)) (sq_nonneg ‖H₀ η‖)
        linarith only [hmul]
      · push Not at hR
        have hb1 : b η = 1 := b.one_of_mem_closedBall (by simp [b, Metric.mem_closedBall, dist_zero_right, hR.le])
        rw [hb1, sub_self, zero_pow two_ne_zero, zero_mul, mul_zero]
        exact Set.indicator_nonneg (fun _ _ => by positivity) _
    -- Step A & B: lower bound |h1Inner g ψ - W0Int g lam' x' τ' φstar| ≥ (1/2) * h1NormSq φ for large j
    obtain ⟨ρ₁, hρ₁, hW_rem_χ⟩ := hW_rem
    obtain ⟨ρ₂, hρ₂, hW_g_χ⟩ := hW_g
    obtain ⟨N₁, hN₁⟩ := hW_rem_χ φ
    obtain ⟨N₂, hN₂⟩ := hW_g_χ φstar
    have hsqrt_η_le : Real.sqrt η ≤ Real.sqrt (h1NormSq φ) := Real.sqrt_le_sqrt hφ_lb
    have hlb_diff : ∀ j ≥ max N₁ N₂,
        (1 / 2 : ℝ) * h1NormSq φ ≤
          |h1Inner (g (k (idx j))) (ψ (k (idx j))) -
            W0Int (g (k (idx j))) (lam' (k (idx j))) (x' (k (idx j))) (τ' (k (idx j))) φstar| := fun j hj => by
      have hge1 : N₁ ≤ k (idx j) := le_trans (le_trans (le_max_left _ _) hj) (hkidx_mono.id_le j)
      have hge2 : N₂ ≤ k (idx j) := le_trans (le_trans (le_max_right _ _) hj) (hkidx_mono.id_le j)
      have h1 := hN₁ (k (idx j)) hge1
      rw [W0Int_eq_h1Inner_profile (g (k (idx j)) - ψ (k (idx j))) φ (ψ (k (idx j)))
        (hψ (k (idx j))).1 (x (k (idx j))) (τ (k (idx j))) (hψ (k (idx j))).2,
        h1Inner_sub_left, h1Inner_self,
        h1NormSq_profile_eq φ (ψ (k (idx j))) (hψ (k (idx j))).1 (x (k (idx j))) (τ (k (idx j))) (hψ (k (idx j))).2] at h1
      have h2 := hN₂ (k (idx j)) hge2
      have hb1 : ρ₁ * Real.sqrt (h1NormSq φ) ≤ (1 / 4 : ℝ) * h1NormSq φ := by
        have hm := mul_le_mul_of_nonneg_right hρ₁.le (Real.sqrt_nonneg (h1NormSq φ))
        have hm2 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsqrt_η_le (by norm_num : (0 : ℝ) ≤ 4)) (Real.sqrt_nonneg (h1NormSq φ))
        have hsq : Real.sqrt (h1NormSq φ) * Real.sqrt (h1NormSq φ) = h1NormSq φ := Real.mul_self_sqrt hφ_pos.le
        have : Real.sqrt (h1NormSq φ) / 4 * Real.sqrt (h1NormSq φ) = (1 / 4 : ℝ) * h1NormSq φ := by
          rw [div_mul_eq_mul_div, hsq]; ring
        linarith only [hm, hm2, this]
      have hb2 : ρ₂ * Real.sqrt (h1NormSq φstar) ≤ (1 / 4 : ℝ) * h1NormSq φ := by
        have hsr := Real.sqrt_le_sqrt hφstar_le
        have hm := mul_le_mul_of_nonneg_right hρ₂.le (Real.sqrt_nonneg (h1NormSq φstar))
        have hm2 := mul_le_mul (div_le_div_of_nonneg_right hsqrt_η_le (by norm_num : (0 : ℝ) ≤ 4)) hsr (Real.sqrt_nonneg _) (by positivity)
        have hsq : Real.sqrt (h1NormSq φ) * Real.sqrt (h1NormSq φ) = h1NormSq φ := Real.mul_self_sqrt hφ_pos.le
        have : Real.sqrt (h1NormSq φ) / 4 * Real.sqrt (h1NormSq φ) = (1 / 4 : ℝ) * h1NormSq φ := by
          rw [div_mul_eq_mul_div, hsq]; ring
        linarith only [hm, hm2, this]
      have h1' : h1NormSq φ - (1 / 4 : ℝ) * h1NormSq φ ≤ h1Inner (g (k (idx j))) (ψ (k (idx j))) := by
        have := (abs_le.mp h1).1; linarith only [this, hb1]
      have h2' : W0Int (g (k (idx j))) (lam' (k (idx j))) (x' (k (idx j))) (τ' (k (idx j))) φstar ≤ (1 / 4 : ℝ) * h1NormSq φ := by
        have := (abs_le.mp h2).2; linarith only [this, hb2]
      have hsub_ge : (1 / 2 : ℝ) * h1NormSq φ ≤
          h1Inner (g (k (idx j))) (ψ (k (idx j))) -
            W0Int (g (k (idx j))) (lam' (k (idx j))) (x' (k (idx j))) (τ' (k (idx j))) φstar := by
        linarith only [h1', h2']
      exact le_trans hsub_ge (le_abs_self _)
    let H_j : ℕ → R3 → ℂ := fun j η =>
      schrodMult (-(s (idx j))) η * ((Real.sqrt (r (idx j)) * (r (idx j))⁻¹ ^ 3 : ℝ) : ℂ) *
        (Real.fourierChar (-inner ℝ (y (idx j)) η) • FourierTransform.fourier (φ : R3 → ℂ) ((r (idx j))⁻¹ • η))
    have hHj_lim : Tendsto (fun j => ∫ η : R3, ‖η‖ ^ 2 * ‖H_j j η - H₀ η‖ ^ 2) atTop (𝓝 0) := by
      -- Dominated convergence with r(idx j) ∈ [M⁻¹, M]!
      obtain ⟨Cφ2, hCφ2⟩ := (FourierTransform.fourier φ).decay' 4 0
      -- Simpler uniform dominating function: ‖H_j j η‖ ≤ √M * M^3 * ‖F φ ((r j)⁻¹ • η)‖
      -- Since (r j)⁻¹ ∈ [M⁻¹, M], ‖(r j)⁻¹ • η‖ ≥ M⁻¹ ‖η‖, so ‖F φ ((r j)⁻¹ • η)‖ ≤ C / (1 + ‖η‖/M)^4!
      obtain ⟨C0, hC0⟩ := (FourierTransform.fourier φ).decay' 0 0
      have hC0_nn : 0 ≤ C0 := by have h := hC0 0; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h; exact le_trans (norm_nonneg _) h
      have hC4_nn : 0 ≤ Cφ2 := by have h := hCφ2 0; simp only [norm_zero, zero_pow (by norm_num : 4 ≠ 0), zero_mul] at h; exact le_trans (by positivity) h
      set D_c : ℝ := 4 * M * M ^ 6 * (C0 + M ^ 4 * Cφ2) ^ 2
      have hDc_nn : 0 ≤ D_c := by dsimp only [D_c]; positivity
      have hdom_int : Integrable (fun η : R3 => D_c * (‖η‖ ^ 2 / (1 + ‖η‖ ^ 4) ^ 2)) volume := by
        -- Compare with (1 + ‖η‖)^(-6) using a bump or direct bound via gauss? Even simpler:
        -- ‖η‖^2 / (1 + ‖η‖^4)^2 ≤ ‖η‖^2 / (1 + ‖η‖^6) ≤ ... let's bound on closedBall 0 1 and complement via product!
        -- Actually we already know `exp(-‖η‖^2)` is integrable and `1/(1 + ‖η‖^4)` is bounded!
        -- Wait: use `integrable_rpow_neg_one_add_norm_sq` or `integrable_inv_one_add_norm_rpow`?
        -- Even simpler: (1 + ‖η‖^4)^(-1) ≤ (1 + (η 0)^4)^(-1/3) ... NO, `((1 + ‖η‖^2)^(-2))`!
        -- On R3, (1 + x^2)^(-1) * (1 + y^2)^(-1) * (1 + z^2)^(-1) is product-integrable!
        -- And ‖η‖^2 / (1 + ‖η‖^4)^2 ≤ 8 / ((1 + (η 0)^2) * (1 + (η 1)^2) * (1 + (η 2)^2))!
        have h1d : Integrable (fun t : ℝ => (1 + t ^ 2)⁻¹) volume := integrable_inv_one_add_sq
        let P3 : R3 → ℝ := fun η => (1 + (η 0) ^ 2)⁻¹ * (1 + (η 1) ^ 2)⁻¹ * (1 + (η 2) ^ 2)⁻¹
        have hP3_int : Integrable P3 volume := by
          let Fp : ℝ × (ℝ × ℝ) → ℝ := fun p => (1 + p.1 ^ 2)⁻¹ * ((1 + p.2.1 ^ 2)⁻¹ * (1 + p.2.2 ^ 2)⁻¹)
          have hFp : Integrable Fp ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume)) :=
            h1d.mul_prod (h1d.mul_prod h1d)
          have heq : P3 = Fp ∘ equivR3Prod := by
            ext η; dsimp only [P3, Fp, Function.comp_apply]
            have hr3 : equivR3Prod η = (η 0, (η 1, η 2)) := by
              have hη : equivR3Prod.symm (η 0, (η 1, η 2)) = η := by
                rw [equivR3Prod_symm_apply]; ext i; fin_cases i <;> rfl
              rw [← hη]; exact equivR3Prod.apply_symm_apply _
            rw [hr3]; ring
          rw [heq]
          exact (measurePreserving_equivR3Prod.integrable_comp_emb equivR3Prod.measurableEmbedding).mpr hFp
        refine (hP3_int.const_mul (D_c * 8)).mono'
          ((continuous_const.mul ((continuous_norm.pow 2).div ((continuous_const.add (continuous_norm.pow 4)).pow 2)
            (fun η => ne_of_gt (by positivity : (0 : ℝ) < (1 + ‖η‖ ^ 4) ^ 2)))).aestronglyMeasurable) (of_forall fun η => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg hDc_nn (by positivity))]
        have hprod_le : (1 + (η 0) ^ 2) * (1 + (η 1) ^ 2) * (1 + (η 2) ^ 2) ≤ 8 * (1 + ‖η‖ ^ 4) ^ 2 := by
          have h0 : (η 0) ^ 2 ≤ ‖η‖ ^ 2 := by
            have := PiLp.norm_apply_le η 0; rw [Real.norm_eq_abs] at this; nlinarith [sq_abs (η 0), abs_nonneg (η 0), norm_nonneg η]
          have h1 : (η 1) ^ 2 ≤ ‖η‖ ^ 2 := by
            have := PiLp.norm_apply_le η 1; rw [Real.norm_eq_abs] at this; nlinarith [sq_abs (η 1), abs_nonneg (η 1), norm_nonneg η]
          have h2 : (η 2) ^ 2 ≤ ‖η‖ ^ 2 := by
            have := PiLp.norm_apply_le η 2; rw [Real.norm_eq_abs] at this; nlinarith [sq_abs (η 2), abs_nonneg (η 2), norm_nonneg η]
          have hc : (1 + (η 0) ^ 2) * (1 + (η 1) ^ 2) * (1 + (η 2) ^ 2) ≤ (1 + ‖η‖ ^ 2) ^ 3 := by
            have h01 : (1 + (η 0) ^ 2) * (1 + (η 1) ^ 2) ≤ (1 + ‖η‖ ^ 2) * (1 + ‖η‖ ^ 2) :=
              mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
            have h012 := mul_le_mul h01 (by linarith : 1 + (η 2) ^ 2 ≤ 1 + ‖η‖ ^ 2) (by positivity) (by positivity)
            linarith only [h012]
          -- (1 + u)^3 ≤ 8 * (1 + u^2)^2 for u = ‖η‖^2 ≥ 0
          set u : ℝ := ‖η‖ ^ 2
          have hu : 0 ≤ u := sq_nonneg _
          have hpoly : (1 + u) ^ 3 ≤ 8 * (1 + u ^ 2) ^ 2 := by
            nlinarith [sq_nonneg (u - 1), sq_nonneg (u ^ 2 - 1), mul_nonneg hu (sq_nonneg (u - 1))]
          have hu2 : u ^ 2 = ‖η‖ ^ 4 := by dsimp only [u]; ring
          rw [hu2] at hpoly
          exact hc.trans hpoly
        have hstep : ‖η‖ ^ 2 / (1 + ‖η‖ ^ 4) ^ 2 ≤ 8 * P3 η := by
          have h1 : ‖η‖ ^ 2 ≤ 1 + ‖η‖ ^ 4 := by nlinarith [sq_nonneg (‖η‖ ^ 2 - 1)]
          -- Wait: we want ‖η‖^2 * ((1+η0^2)(1+η1^2)(1+η2^2)) ≤ 8 * (1 + ‖η‖^4)^2!
          -- Check for u = ‖η‖^2: u * (1 + u)^3 ≤ 8 * (1 + u^2)^2!
          -- Expand: u*(1+3u+3u^2+u^3) = u + 3u^2 + 3u^3 + u^4 vs 8*(1 + 2u^2 + u^4) = 8 + 16u^2 + 8u^4!
          -- YES! 8 + 16u^2 + 8u^4 - (u + 3u^2 + 3u^3 + u^4) = 8 - u + 13u^2 - 3u^3 + 7u^4 ≥ 0!
          have hP3_eq : P3 η = ((1 + (η 0) ^ 2) * (1 + (η 1) ^ 2) * (1 + (η 2) ^ 2))⁻¹ := by
            dsimp only [P3]; rw [mul_inv, mul_inv]
          rw [hP3_eq, div_le_iff₀ (by positivity)]
          have hposP : 0 < (1 + (η 0) ^ 2) * (1 + (η 1) ^ 2) * (1 + (η 2) ^ 2) := by positivity
          have hrew : 8 * ((1 + (η 0) ^ 2) * (1 + (η 1) ^ 2) * (1 + (η 2) ^ 2))⁻¹ * (1 + ‖η‖ ^ 4) ^ 2 =
              8 * (1 + ‖η‖ ^ 4) ^ 2 / ((1 + (η 0) ^ 2) * (1 + (η 1) ^ 2) * (1 + (η 2) ^ 2)) := by ring
          rw [hrew, le_div_iff₀ hposP]
          have h0 : (η 0) ^ 2 ≤ ‖η‖ ^ 2 := by
            have := PiLp.norm_apply_le η 0; rw [Real.norm_eq_abs] at this; nlinarith [sq_abs (η 0), abs_nonneg (η 0), norm_nonneg η]
          have h1' : (η 1) ^ 2 ≤ ‖η‖ ^ 2 := by
            have := PiLp.norm_apply_le η 1; rw [Real.norm_eq_abs] at this; nlinarith [sq_abs (η 1), abs_nonneg (η 1), norm_nonneg η]
          have h2' : (η 2) ^ 2 ≤ ‖η‖ ^ 2 := by
            have := PiLp.norm_apply_le η 2; rw [Real.norm_eq_abs] at this; nlinarith [sq_abs (η 2), abs_nonneg (η 2), norm_nonneg η]
          have hc : (1 + (η 0) ^ 2) * (1 + (η 1) ^ 2) * (1 + (η 2) ^ 2) ≤ (1 + ‖η‖ ^ 2) ^ 3 := by
            have h01 : (1 + (η 0) ^ 2) * (1 + (η 1) ^ 2) ≤ (1 + ‖η‖ ^ 2) * (1 + ‖η‖ ^ 2) :=
              mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
            have h012 := mul_le_mul h01 (by linarith : 1 + (η 2) ^ 2 ≤ 1 + ‖η‖ ^ 2) (by positivity) (by positivity)
            linarith only [h012]
          set u : ℝ := ‖η‖ ^ 2
          have hu : 0 ≤ u := sq_nonneg _
          have hpoly : u * (1 + u) ^ 3 ≤ 8 * (1 + u ^ 2) ^ 2 := by
            nlinarith [sq_nonneg (u - 1), sq_nonneg (u ^ 2 - 1), sq_nonneg (2 * u ^ 2 - u),
              mul_nonneg hu (sq_nonneg (u - 1))]
          have hu2 : u ^ 2 = ‖η‖ ^ 4 := by dsimp only [u]; ring
          rw [hu2] at hpoly
          have hmul := mul_le_mul_of_nonneg_left hc hu
          calc ‖η‖ ^ 2 * ((1 + (η 0) ^ 2) * (1 + (η 1) ^ 2) * (1 + (η 2) ^ 2))
              ≤ u * (1 + u) ^ 3 := hmul
            _ ≤ 8 * (1 + ‖η‖ ^ 4) ^ 2 := hpoly
        have hmul := mul_le_mul_of_nonneg_left hstep hDc_nn
        linarith only [hmul]
      rw [show (0 : ℝ) = ∫ _η : R3, (0 : ℝ) by simp]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence _ ?_ hdom_int ?_ ?_
      · intro j
        have hcHj : Continuous (H_j j) := by
          dsimp only [H_j]; simp_rw [hFφ]
          have h1 : (fun η : R3 => schrodMult (-(s (idx j))) η * ((Real.sqrt (r (idx j)) * (r (idx j))⁻¹ ^ 3 : ℝ) : ℂ) *
              (Real.fourierChar (-inner ℝ (y (idx j)) η) •
                (FourierTransform.fourier φ : SchwartzMap R3 ℂ) ((r (idx j))⁻¹ • η))) =
              fun η => schrodMult (-(s (idx j))) η * ((Real.sqrt (r (idx j)) * (r (idx j))⁻¹ ^ 3 : ℝ) : ℂ) *
                ((Real.fourierChar (-inner ℝ (y (idx j)) η) : ℂ) *
                  (FourierTransform.fourier φ : SchwartzMap R3 ℂ) ((r (idx j))⁻¹ • η)) := by
            ext η; simp [Circle.smul_def, smul_eq_mul]
          rw [h1]
          exact ((continuous_schrodMult _).mul continuous_const).mul
            ((contDiff_fourierChar_inner_inf _).continuous.mul
              ((FourierTransform.fourier φ).continuous.comp (contDiff_const_smul_R3 _).continuous))
        exact ((continuous_norm.pow 2).mul ((hcHj.sub hH₀_cd.continuous).norm.pow 2)).aestronglyMeasurable
      · intro j; refine of_forall fun η => ?_
        rw [Real.norm_of_nonneg (by positivity)]
        have hbd_any : ∀ (rr : ℝ), M⁻¹ ≤ rr → rr ≤ M →
            ‖(FourierTransform.fourier φ : SchwartzMap R3 ℂ) (rr⁻¹ • η)‖ ≤ (C0 + M ^ 4 * Cφ2) / (1 + ‖η‖ ^ 4) := fun rr hlo hhi => by
          have hrr_pos : 0 < rr := lt_of_lt_of_le (inv_pos.mpr hM_pos) hlo
          have h0 := hC0 (rr⁻¹ • η); simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0
          have h4 := hCφ2 (rr⁻¹ • η); simp only [norm_iteratedFDeriv_zero, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hrr_pos), mul_pow] at h4
          have hinv_ge : M⁻¹ ≤ rr⁻¹ := (inv_le_inv₀ hM_pos hrr_pos).mpr hhi
          have hinv4 : M⁻¹ ^ 4 * ‖η‖ ^ 4 ≤ rr⁻¹ ^ 4 * ‖η‖ ^ 4 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hinv_ge 4) (by positivity)
          have h4' : ‖η‖ ^ 4 * ‖(FourierTransform.fourier φ : SchwartzMap R3 ℂ) (rr⁻¹ • η)‖ ≤ M ^ 4 * Cφ2 := by
            have hm := mul_le_mul_of_nonneg_right hinv4 (norm_nonneg ((FourierTransform.fourier φ : SchwartzMap R3 ℂ) (rr⁻¹ • η)))
            have hle : M⁻¹ ^ 4 * (‖η‖ ^ 4 * ‖(FourierTransform.fourier φ : SchwartzMap R3 ℂ) (rr⁻¹ • η)‖) ≤ Cφ2 := by
              have ha : M⁻¹ ^ 4 * (‖η‖ ^ 4 * ‖(FourierTransform.fourier φ : SchwartzMap R3 ℂ) (rr⁻¹ • η)‖) =
                  M⁻¹ ^ 4 * ‖η‖ ^ 4 * ‖(FourierTransform.fourier φ : SchwartzMap R3 ℂ) (rr⁻¹ • η)‖ := by ring
              have hb : rr⁻¹ ^ 4 * ‖η‖ ^ 4 * ‖(FourierTransform.fourier φ : SchwartzMap R3 ℂ) (rr⁻¹ • η)‖ ≤ Cφ2 := h4
              linarith only [hm, ha, hb]
            have hm2 := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ M ^ 4)
            have hM4 : M ^ 4 * M⁻¹ ^ 4 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hM_pos.ne', one_pow]
            calc ‖η‖ ^ 4 * ‖(FourierTransform.fourier φ : SchwartzMap R3 ℂ) (rr⁻¹ • η)‖
                = (M ^ 4 * M⁻¹ ^ 4) * (‖η‖ ^ 4 * ‖(FourierTransform.fourier φ : SchwartzMap R3 ℂ) (rr⁻¹ • η)‖) := by rw [hM4, one_mul]
              _ = M ^ 4 * (M⁻¹ ^ 4 * (‖η‖ ^ 4 * ‖(FourierTransform.fourier φ : SchwartzMap R3 ℂ) (rr⁻¹ • η)‖)) := by ring
              _ ≤ M ^ 4 * Cφ2 := hm2
          rw [le_div_iff₀ (by positivity)]
          have h0' : ‖(FourierTransform.fourier φ : SchwartzMap R3 ℂ) (rr⁻¹ • η)‖ ≤ C0 := h0
          have hexp : ‖(FourierTransform.fourier φ : SchwartzMap R3 ℂ) (rr⁻¹ • η)‖ * (1 + ‖η‖ ^ 4) =
              ‖(FourierTransform.fourier φ : SchwartzMap R3 ℂ) (rr⁻¹ • η)‖ +
              ‖η‖ ^ 4 * ‖(FourierTransform.fourier φ : SchwartzMap R3 ℂ) (rr⁻¹ • η)‖ := by ring
          linarith only [h0', h4', hexp]
        have hHj_le : ‖H_j j η‖ ≤ Real.sqrt M * M ^ 3 * ((C0 + M ^ 4 * Cφ2) / (1 + ‖η‖ ^ 4)) := by
          have hrj : 0 < r (idx j) := hr_pos (idx j)
          dsimp only [H_j]
          rw [norm_mul, norm_mul, norm_schrodMult, one_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by positivity : 0 < Real.sqrt (r (idx j)) * (r (idx j))⁻¹ ^ 3), Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe,
            one_mul, hFφ]
          have h1 := Real.sqrt_le_sqrt (hr_mem (idx j)).2
          have h2 : (r (idx j))⁻¹ ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (by positivity) ((inv_le_comm₀ hrj hM_pos).mpr (hr_mem (idx j)).1) 3
          have h3 := hbd_any (r (idx j)) (hr_mem (idx j)).1 (hr_mem (idx j)).2
          exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (norm_nonneg _) (by positivity)
        have hH0_le : ‖H₀ η‖ ≤ Real.sqrt M * M ^ 3 * ((C0 + M ^ 4 * Cφ2) / (1 + ‖η‖ ^ 4)) := by
          dsimp only [H₀]
          rw [norm_mul, norm_mul, norm_schrodMult, one_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by positivity), Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe,
            one_mul, hFφ]
          have h1 := Real.sqrt_le_sqrt hr₀_mem.2
          have h2 : r₀⁻¹ ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (by positivity) ((inv_le_comm₀ hr₀_pos hM_pos).mpr hr₀_mem.1) 3
          have h3 := hbd_any r₀ hr₀_mem.1 hr₀_mem.2
          exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (norm_nonneg _) (by positivity)
        have hsub : ‖H_j j η - H₀ η‖ ^ 2 ≤ D_c / (1 + ‖η‖ ^ 4) ^ 2 := by
          have h1 : ‖H_j j η - H₀ η‖ ≤ 2 * (Real.sqrt M * M ^ 3 * ((C0 + M ^ 4 * Cφ2) / (1 + ‖η‖ ^ 4))) := by
            calc ‖H_j j η - H₀ η‖ ≤ ‖H_j j η‖ + ‖H₀ η‖ := norm_sub_le _ _
              _ ≤ _ := by linarith only [hHj_le, hH0_le]
          have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          refine h2.trans_eq ?_
          dsimp only [D_c]
          rw [mul_pow, mul_pow, mul_pow, div_pow, Real.sq_sqrt hM_pos.le]; ring
        have hmul := mul_le_mul_of_nonneg_left hsub (sq_nonneg ‖η‖)
        have heq : ‖η‖ ^ 2 * (D_c / (1 + ‖η‖ ^ 4) ^ 2) = D_c * (‖η‖ ^ 2 / (1 + ‖η‖ ^ 4) ^ 2) := by ring
        linarith only [hmul, heq]
      · refine of_forall fun η => ?_
        have hsm_lim : Tendsto (fun j => schrodMult (-(s (idx j))) η) atTop (𝓝 (schrodMult (-s₀) η)) := by
          unfold schrodMult
          exact (Complex.continuous_exp.tendsto _).comp
            (((Complex.continuous_ofReal.tendsto _).comp
              ((((tendsto_const_nhds.mul hs_lim'.neg).mul tendsto_const_nhds).neg))).mul_const Complex.I)
        have hco_lim : Tendsto (fun j => ((Real.sqrt (r (idx j)) * (r (idx j))⁻¹ ^ 3 : ℝ) : ℂ)) atTop
            (𝓝 (((Real.sqrt r₀ * r₀⁻¹ ^ 3 : ℝ) : ℂ))) :=
          (Complex.continuous_ofReal.tendsto _).comp
            (((Real.continuous_sqrt.tendsto _).comp hr_lim').mul ((hr_lim'.inv₀ hr₀_pos.ne').pow 3))
        have hfc_lim : Tendsto (fun j => (Real.fourierChar (-inner ℝ (y (idx j)) η) : ℂ)) atTop
            (𝓝 (Real.fourierChar (-inner ℝ y₀ η) : ℂ)) := by
          have hfun : ∀ z : R3, (Real.fourierChar (-inner ℝ z η) : ℂ) =
              Complex.exp ((-(2 * Real.pi * inner ℝ z η) : ℝ) * Complex.I) := fun z => by
            rw [Real.fourierChar_apply]; congr 1; push_cast; ring
          simp_rw [hfun]
          exact (Complex.continuous_exp.tendsto _).comp
            (((Complex.continuous_ofReal.tendsto _).comp
              ((tendsto_const_nhds.mul (((innerSL ℝ).flip η).continuous.tendsto y₀ |>.comp hy_lim')).neg)).mul_const Complex.I)
        have hφ_lim : Tendsto (fun j => FourierTransform.fourier (φ : R3 → ℂ) ((r (idx j))⁻¹ • η)) atTop
            (𝓝 (FourierTransform.fourier (φ : R3 → ℂ) (r₀⁻¹ • η))) := by
          simp_rw [hFφ]
          exact ((FourierTransform.fourier φ).continuous.tendsto _).comp
            ((hr_lim'.inv₀ hr₀_pos.ne').smul_const η)
        have hH_lim : Tendsto (fun j => H_j j η) atTop (𝓝 (H₀ η)) := by
          have h1 : ∀ j, H_j j η = schrodMult (-(s (idx j))) η * ((Real.sqrt (r (idx j)) * (r (idx j))⁻¹ ^ 3 : ℝ) : ℂ) *
              ((Real.fourierChar (-inner ℝ (y (idx j)) η) : ℂ) * FourierTransform.fourier (φ : R3 → ℂ) ((r (idx j))⁻¹ • η)) :=
            fun j => by dsimp only [H_j]; simp only [Circle.smul_def, smul_eq_mul]
          have h0 : H₀ η = schrodMult (-s₀) η * ((Real.sqrt r₀ * r₀⁻¹ ^ 3 : ℝ) : ℂ) *
              ((Real.fourierChar (-inner ℝ y₀ η) : ℂ) * FourierTransform.fourier (φ : R3 → ℂ) (r₀⁻¹ • η)) := by
            dsimp only [H₀]; simp only [Circle.smul_def, smul_eq_mul]
          simp_rw [h1, h0]
          exact (hsm_lim.mul hco_lim).mul (hfc_lim.mul hφ_lim)
        have h0 := tendsto_const_nhds (x := ‖η‖ ^ 2) |>.mul ((hH_lim.sub (tendsto_const_nhds (x := H₀ η))).norm.pow 2)
        simpa only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero] using h0
    -- For each j, bound |h1Inner (g n) (ψ n) - W0Int (g n) (lam' n) (x' n) (τ' n) φstar|
    have hdiff_bound : ∀ j : ℕ,
        |h1Inner (g (k (idx j))) (ψ (k (idx j))) -
          W0Int (g (k (idx j))) (lam' (k (idx j))) (x' (k (idx j))) (τ' (k (idx j))) φstar| ≤
        Real.sqrt E_b * Real.sqrt (2 * (∫ η : R3, ‖η‖ ^ 2 * ‖H_j j η - H₀ η‖ ^ 2) +
          2 * (∫ η : R3, ‖η‖ ^ 2 * ‖H₀ η - Fstar_fun η‖ ^ 2)) := fun j => by
      set n := k (idx j)
      have hlam_n := (hψ n).1
      have hlam'_n := hlam' n
      obtain ⟨φs_sc, hφs_sc⟩ := schwartz_rescale_translate φstar hlam'_n (x' n)
      have hφs_eq : (fun z => ((Real.sqrt (lam' n) : ℝ) : ℂ) * φstar (lam' n • (z - x' n))) = (φs_sc : R3 → ℂ) :=
        funext fun z => (hφs_sc z).symm
      -- Express difference as a single integral over ξ, then substitute ξ = lam' n • η
      let Dξ : R3 → ℂ := fun ξ =>
        FourierTransform.fourier (ψ n : R3 → ℂ) ξ -
          schrodMult (-(τ' n)) ξ * FourierTransform.fourier (φs_sc : R3 → ℂ) ξ
      have hDξ_eq : ∀ ξ : R3,
          ‖ξ‖ ^ 2 * (FourierTransform.fourier (g n : R3 → ℂ) ξ * star (FourierTransform.fourier (ψ n : R3 → ℂ) ξ)).re -
          ‖ξ‖ ^ 2 * (Complex.exp ((-(4 * Real.pi ^ 2 * τ' n * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
            FourierTransform.fourier (g n : R3 → ℂ) ξ * star (FourierTransform.fourier (φs_sc : R3 → ℂ) ξ)).re =
          ‖ξ‖ ^ 2 * (FourierTransform.fourier (g n : R3 → ℂ) ξ * star (Dξ ξ)).re := fun ξ => by
        dsimp only [Dξ]
        have hst : star (schrodMult (-(τ' n)) ξ) =
            Complex.exp ((-(4 * Real.pi ^ 2 * τ' n * ‖ξ‖ ^ 2) : ℝ) * Complex.I) := by
          rw [Complex.star_def, conj_schrodMult (-(τ' n)) ξ]; unfold schrodMult; congr 1; push_cast; ring
        rw [star_sub, star_mul, hst, mul_sub, Complex.sub_re, mul_sub]
        congr 2; congr 1; ring
      have hDξ_norm : ∀ ξ : R3,
          ‖ξ‖ ^ 2 * ‖Dξ ξ‖ ^ 2 =
          ((lam' n) ^ (-3 : ℤ) : ℝ) * (‖(lam' n)⁻¹ • ξ‖ ^ 2 * ‖H_j j ((lam' n)⁻¹ • ξ) - Fstar_fun ((lam' n)⁻¹ • ξ)‖ ^ 2) := fun ξ => by
        dsimp only [Dξ, H_j]
        rw [fourier_profile_eq φ (ψ n) hlam_n (x n) (τ n) (hψ n).2 ξ,
          fourier_rescale_translate φstar φs_sc hlam'_n (x' n) hφs_sc ξ, hF_φstar]
        have hsm : schrodMult (-(τ n)) ξ = schrodMult (-(τ' n)) ξ * schrodMult (-(s (idx j))) ((lam' n)⁻¹ • ξ) := by
          unfold schrodMult; rw [← Complex.exp_add, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam'_n), mul_pow]
          congr 1
          have hln : (lam' (k (idx j)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hlam' (k (idx j))).ne'
          dsimp only [s, n]; push_cast; field_simp [hln]; ring
        have hfc : (Real.fourierChar (-inner ℝ (x n) ξ) : ℂ) =
            (Real.fourierChar (-inner ℝ (x' n) ξ) : ℂ) * (Real.fourierChar (-inner ℝ (y (idx j)) ((lam' n)⁻¹ • ξ)) : ℂ) := by
          rw [Real.fourierChar_apply, Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_add]
          congr 1
          have hin : inner ℝ (y (idx j)) ((lam' n)⁻¹ • ξ) = inner ℝ (x n - x' n) ξ := by
            dsimp only [y, n]; rw [inner_smul_left, inner_smul_right]; simp only [conj_trivial]
            rw [← mul_assoc, mul_inv_cancel₀ hlam'_n.ne', one_mul]
          rw [hin, inner_sub_left]; push_cast; ring
        have harg : (lam n)⁻¹ • ξ = (r (idx j))⁻¹ • ((lam' n)⁻¹ • ξ) := by
          rw [smul_smul]; congr 1; dsimp only [r]; change (lam n)⁻¹ = (lam n / lam' n)⁻¹ * (lam' n)⁻¹
          field_simp [hlam_n.ne', hlam'_n.ne']
        have hcoef : Real.sqrt (lam n) * (lam n)⁻¹ ^ 3 =
            (Real.sqrt (lam' n) * (lam' n)⁻¹ ^ 3) * (Real.sqrt (r (idx j)) * (r (idx j))⁻¹ ^ 3) := by
          have hsr : Real.sqrt (r (idx j)) = Real.sqrt (lam n) / Real.sqrt (lam' n) := Real.sqrt_div hlam_n.le (lam' n)
          have hsr' : Real.sqrt (lam' n) ≠ 0 := (Real.sqrt_pos.mpr hlam'_n).ne'
          rw [hsr]; dsimp only [r]; change Real.sqrt (lam n) * (lam n)⁻¹ ^ 3 =
            Real.sqrt (lam' n) * (lam' n)⁻¹ ^ 3 * (Real.sqrt (lam n) / Real.sqrt (lam' n) * (lam n / lam' n)⁻¹ ^ 3)
          field_simp [hlam_n.ne', hlam'_n.ne', hsr']
        have hfac : schrodMult (-(τ n)) ξ * ((Real.sqrt (lam n) * (lam n)⁻¹ ^ 3 : ℝ) : ℂ) *
            (Real.fourierChar (-inner ℝ (x n) ξ) • FourierTransform.fourier (φ : R3 → ℂ) ((lam n)⁻¹ • ξ)) -
            schrodMult (-(τ' n)) ξ * (((Real.sqrt (lam' n) * (lam' n)⁻¹ ^ 3 : ℝ) : ℂ) *
              (Real.fourierChar (-inner ℝ (x' n) ξ) • Fstar_fun ((lam' n)⁻¹ • ξ))) =
            (schrodMult (-(τ' n)) ξ * ((Real.sqrt (lam' n) * (lam' n)⁻¹ ^ 3 : ℝ) : ℂ) *
              (Real.fourierChar (-inner ℝ (x' n) ξ) : ℂ)) *
              (schrodMult (-(s (idx j))) ((lam' n)⁻¹ • ξ) * ((Real.sqrt (r (idx j)) * (r (idx j))⁻¹ ^ 3 : ℝ) : ℂ) *
                (Real.fourierChar (-inner ℝ (y (idx j)) ((lam' n)⁻¹ • ξ)) •
                  FourierTransform.fourier (φ : R3 → ℂ) ((r (idx j))⁻¹ • ((lam' n)⁻¹ • ξ))) -
                Fstar_fun ((lam' n)⁻¹ • ξ)) := by
          simp only [Circle.smul_def, smul_eq_mul]
          rw [hsm, hfc, harg, hcoef, Complex.ofReal_mul]; ring
        rw [hfac, norm_mul, norm_mul, norm_mul, norm_schrodMult, one_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by positivity), norm_fourierChar_coe, mul_one,
          norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam'_n), mul_pow, mul_pow, mul_pow,
          Real.sq_sqrt hlam'_n.le, zpow_neg, zpow_ofNat]
        field_simp [hlam'_n.ne']
      -- Cauchy-Schwarz via AM-GM
      have hDξ_int : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖Dξ ξ‖ ^ 2) volume := by
        have hFψ := freq_kin_integrable (ψ n)
        have hFφs := freq_kin_integrable φs_sc
        have hcont : Continuous (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖Dξ ξ‖ ^ 2) := by
          dsimp only [Dξ]
          have h1 : ∀ ξ, FourierTransform.fourier (ψ n : R3 → ℂ) ξ = (FourierTransform.fourier (ψ n) : SchwartzMap R3 ℂ) ξ :=
            fun ξ => (congrFun (SchwartzMap.fourier_coe (ψ n)) ξ).symm
          have h2 : ∀ ξ, FourierTransform.fourier (φs_sc : R3 → ℂ) ξ = (FourierTransform.fourier φs_sc : SchwartzMap R3 ℂ) ξ :=
            fun ξ => (congrFun (SchwartzMap.fourier_coe φs_sc) ξ).symm
          simp_rw [h1, h2]
          exact (continuous_norm.pow 2).mul
            (((FourierTransform.fourier (ψ n)).continuous.sub
              ((continuous_schrodMult _).mul (FourierTransform.fourier φs_sc).continuous)).norm.pow 2)
        refine ((hFψ.add hFφs).const_mul 2).mono' hcont.aestronglyMeasurable (of_forall fun ξ => ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        dsimp only [Dξ, Pi.add_apply]
        have h1 : ‖FourierTransform.fourier (ψ n : R3 → ℂ) ξ - schrodMult (-(τ' n)) ξ * FourierTransform.fourier (φs_sc : R3 → ℂ) ξ‖ ^ 2 ≤
            2 * ‖FourierTransform.fourier (ψ n : R3 → ℂ) ξ‖ ^ 2 + 2 * ‖FourierTransform.fourier (φs_sc : R3 → ℂ) ξ‖ ^ 2 := by
          have ha : ‖FourierTransform.fourier (ψ n : R3 → ℂ) ξ - schrodMult (-(τ' n)) ξ * FourierTransform.fourier (φs_sc : R3 → ℂ) ξ‖ ≤
              ‖FourierTransform.fourier (ψ n : R3 → ℂ) ξ‖ + ‖FourierTransform.fourier (φs_sc : R3 → ℂ) ξ‖ := by
            calc _ ≤ ‖FourierTransform.fourier (ψ n : R3 → ℂ) ξ‖ + ‖schrodMult (-(τ' n)) ξ * FourierTransform.fourier (φs_sc : R3 → ℂ) ξ‖ :=
                  norm_sub_le _ _
              _ = _ := by rw [norm_mul, norm_schrodMult, one_mul]
          have ha2 := pow_le_pow_left₀ (norm_nonneg _) ha 2
          nlinarith [ha2, sq_nonneg (‖FourierTransform.fourier (ψ n : R3 → ℂ) ξ‖ - ‖FourierTransform.fourier (φs_sc : R3 → ℂ) ξ‖)]
        have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖ξ‖)
        have heq : 2 * (‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ n : R3 → ℂ) ξ‖ ^ 2 + ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (φs_sc : R3 → ℂ) ξ‖ ^ 2) =
            ‖ξ‖ ^ 2 * (2 * ‖FourierTransform.fourier (ψ n : R3 → ℂ) ξ‖ ^ 2 + 2 * ‖FourierTransform.fourier (φs_sc : R3 → ℂ) ξ‖ ^ 2) := by ring
        linarith only [hmul, heq]
      have hDξ_val : ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖Dξ ξ‖ ^ 2 =
          ∫ η : R3, ‖η‖ ^ 2 * ‖H_j j η - Fstar_fun η‖ ^ 2 := by
        simp_rw [hDξ_norm]
        rw [integral_const_mul,
          Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure R3))
            (f := fun η : R3 => ‖η‖ ^ 2 * ‖H_j j η - Fstar_fun η‖ ^ 2)
            (lam' n)⁻¹ (hR := (inv_pos.mpr hlam'_n).le),
          finrank_R3_lp, inv_pow, inv_inv, smul_eq_mul, zpow_neg, zpow_ofNat]
        field_simp [hlam'_n.ne']
      have htri : ∫ η : R3, ‖η‖ ^ 2 * ‖H_j j η - Fstar_fun η‖ ^ 2 ≤
          2 * (∫ η : R3, ‖η‖ ^ 2 * ‖H_j j η - H₀ η‖ ^ 2) +
          2 * (∫ η : R3, ‖η‖ ^ 2 * ‖H₀ η - Fstar_fun η‖ ^ 2) := by
        have hint1 : Integrable (fun η : R3 => ‖η‖ ^ 2 * ‖H_j j η - H₀ η‖ ^ 2) volume := by
          have hHjk : Integrable (fun η : R3 => ‖η‖ ^ 2 * ‖H_j j η‖ ^ 2) volume := by
            have h1 : (fun η : R3 => ‖η‖ ^ 2 * ‖H_j j η‖ ^ 2) =
                fun η => ((r (idx j)) ^ (-3 : ℤ) : ℝ) * (‖(r (idx j))⁻¹ • η‖ ^ 2 * ‖FourierTransform.fourier (φ : R3 → ℂ) ((r (idx j))⁻¹ • η)‖ ^ 2) := by
              ext η; dsimp only [H_j]
              rw [norm_mul, norm_mul, norm_schrodMult, one_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos (by positivity), Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul,
                norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hr_pos (idx j))), mul_pow, mul_pow, mul_pow,
                Real.sq_sqrt (hr_pos (idx j)).le, zpow_neg, zpow_ofNat]
              field_simp [(hr_pos (idx j)).ne']
            rw [h1]; exact ((freq_kin_integrable φ).comp_smul (inv_ne_zero (hr_pos (idx j)).ne')).const_mul _
          have hcHj : Continuous (H_j j) := by
            dsimp only [H_j]; simp_rw [hFφ]
            have h1 : (fun η : R3 => schrodMult (-(s (idx j))) η * ((Real.sqrt (r (idx j)) * (r (idx j))⁻¹ ^ 3 : ℝ) : ℂ) *
                (Real.fourierChar (-inner ℝ (y (idx j)) η) •
                  (FourierTransform.fourier φ : SchwartzMap R3 ℂ) ((r (idx j))⁻¹ • η))) =
                fun η => schrodMult (-(s (idx j))) η * ((Real.sqrt (r (idx j)) * (r (idx j))⁻¹ ^ 3 : ℝ) : ℂ) *
                  ((Real.fourierChar (-inner ℝ (y (idx j)) η) : ℂ) *
                    (FourierTransform.fourier φ : SchwartzMap R3 ℂ) ((r (idx j))⁻¹ • η)) := by
              ext η; simp [Circle.smul_def, smul_eq_mul]
            rw [h1]
            exact ((continuous_schrodMult _).mul continuous_const).mul
              ((contDiff_fourierChar_inner_inf _).continuous.mul
                ((FourierTransform.fourier φ).continuous.comp (contDiff_const_smul_R3 _).continuous))
          refine ((hHjk.add hH₀_kin).const_mul 2).mono'
            ((continuous_norm.pow 2).mul ((hcHj.sub hH₀_cd.continuous).norm.pow 2)).aestronglyMeasurable
            (of_forall fun η => ?_)
          rw [Real.norm_of_nonneg (by positivity)]; dsimp only [Pi.add_apply]
          have h1 : ‖H_j j η - H₀ η‖ ^ 2 ≤ 2 * ‖H_j j η‖ ^ 2 + 2 * ‖H₀ η‖ ^ 2 := by
            have ha2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (H_j j η) (H₀ η)) 2
            nlinarith [ha2, sq_nonneg (‖H_j j η‖ - ‖H₀ η‖)]
          have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖η‖)
          linarith only [hmul]
        have hint2 : Integrable (fun η : R3 => ‖η‖ ^ 2 * ‖H₀ η - Fstar_fun η‖ ^ 2) volume := by
          refine hH₀_kin.mono' (((continuous_norm.pow 2).mul ((hH₀_cd.continuous.sub hFs_cd.continuous).norm.pow 2)).aestronglyMeasurable)
            (of_forall fun η => ?_)
          rw [Real.norm_of_nonneg (by positivity)]; dsimp only [Fstar_fun]
          have hf : H₀ η - ((b η : ℝ) : ℂ) * H₀ η = (((1 - b η : ℝ) : ℂ)) * H₀ η := by
            rw [Complex.ofReal_sub, Complex.ofReal_one]; ring
          rw [hf, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr b.le_one), mul_pow]
          have hb1 : (1 - b η) ^ 2 ≤ 1 := by nlinarith [b.nonneg' η, b.le_one (x := η)]
          have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb1 (sq_nonneg ‖η‖)) (sq_nonneg ‖H₀ η‖)
          linarith only [hmul]
        have hint_lhs : Integrable (fun η : R3 => ‖η‖ ^ 2 * ‖H_j j η - Fstar_fun η‖ ^ 2) volume := by
          have h1 : Integrable (fun ξ : R3 => ((lam' n) ^ (-3 : ℤ) : ℝ) *
              (‖(lam' n)⁻¹ • ξ‖ ^ 2 * ‖H_j j ((lam' n)⁻¹ • ξ) - Fstar_fun ((lam' n)⁻¹ • ξ)‖ ^ 2)) volume := by
            simp_rw [← hDξ_norm]; exact hDξ_int
          have h2 := h1.const_mul ((lam' n) ^ (3 : ℤ) : ℝ)
          have h3 : (fun ξ : R3 => ((lam' n) ^ (3 : ℤ) : ℝ) * (((lam' n) ^ (-3 : ℤ) : ℝ) *
              (‖(lam' n)⁻¹ • ξ‖ ^ 2 * ‖H_j j ((lam' n)⁻¹ • ξ) - Fstar_fun ((lam' n)⁻¹ • ξ)‖ ^ 2))) =
              fun ξ => ‖(lam' n)⁻¹ • ξ‖ ^ 2 * ‖H_j j ((lam' n)⁻¹ • ξ) - Fstar_fun ((lam' n)⁻¹ • ξ)‖ ^ 2 := by
            ext ξ; rw [← mul_assoc, ← zpow_add₀ hlam'_n.ne', add_neg_cancel, zpow_zero, one_mul]
          rw [h3] at h2
          have h4 := h2.comp_smul hlam'_n.ne'
          simpa only [smul_smul, inv_mul_cancel₀ hlam'_n.ne', one_smul] using h4
        have hrhs_i : Integrable (fun η : R3 => 2 * (‖η‖ ^ 2 * ‖H_j j η - H₀ η‖ ^ 2) + 2 * (‖η‖ ^ 2 * ‖H₀ η - Fstar_fun η‖ ^ 2)) volume := (hint1.const_mul 2).add (hint2.const_mul 2)
        have hmono := integral_mono hint_lhs hrhs_i fun η => by
          have ha : ‖H_j j η - Fstar_fun η‖ ≤ ‖H_j j η - H₀ η‖ + ‖H₀ η - Fstar_fun η‖ := by
            have : H_j j η - Fstar_fun η = (H_j j η - H₀ η) + (H₀ η - Fstar_fun η) := by ring
            rw [this]; exact norm_add_le _ _
          have hsq : ‖H_j j η - Fstar_fun η‖ ^ 2 ≤ 2 * ‖H_j j η - H₀ η‖ ^ 2 + 2 * ‖H₀ η - Fstar_fun η‖ ^ 2 := by
            have ha2 := pow_le_pow_left₀ (norm_nonneg _) ha 2
            nlinarith [ha2, sq_nonneg (‖H_j j η - H₀ η‖ - ‖H₀ η - Fstar_fun η‖)]
          have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg ‖η‖)
          dsimp only [Pi.add_apply]; linarith only [hmul]
        rw [integral_add (hint1.const_mul 2) (hint2.const_mul 2), integral_const_mul, integral_const_mul] at hmono
        exact hmono
      have hcs : |h1Inner (g n) (ψ n) - W0Int (g n) (lam' n) (x' n) (τ' n) φstar| ≤
          Real.sqrt (h1NormSq (g n)) * Real.sqrt (∫ ξ : R3, ‖ξ‖ ^ 2 * ‖Dξ ξ‖ ^ 2) := by
        refine sq_le_of_amgm_kh2 (abs_nonneg _) (h1NormSq_nonneg (g n)) (integral_nonneg fun _ => by positivity) fun c hc => ?_
        have hint_W : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 *
            (Complex.exp ((-(4 * Real.pi ^ 2 * τ' n * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
              FourierTransform.fourier (g n : R3 → ℂ) ξ * star (FourierTransform.fourier (φs_sc : R3 → ℂ) ξ)).re) volume := by
          have hFg := freq_kin_integrable (g n)
          have hFφ := freq_kin_integrable φs_sc
          have h1 : ∀ ξ, FourierTransform.fourier (g n : R3 → ℂ) ξ = (FourierTransform.fourier (g n) : SchwartzMap R3 ℂ) ξ :=
            fun ξ => (congrFun (SchwartzMap.fourier_coe (g n)) ξ).symm
          have h2 : ∀ ξ, FourierTransform.fourier (φs_sc : R3 → ℂ) ξ = (FourierTransform.fourier φs_sc : SchwartzMap R3 ℂ) ξ :=
            fun ξ => (congrFun (SchwartzMap.fourier_coe φs_sc) ξ).symm
          refine ((hFg.add hFφ).const_mul (1 / 2 : ℝ)).mono' ?_ (of_forall fun ξ => ?_)
          · simp_rw [h1, h2]
            exact ((continuous_norm.pow 2).mul (Complex.continuous_re.comp
              (((continuous_schrodMult _).mul (FourierTransform.fourier (g n)).continuous).mul
                (Complex.continuous_conj.comp (FourierTransform.fourier φs_sc).continuous)))).aestronglyMeasurable
          · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
            have hre := Complex.abs_re_le_norm (schrodMult (τ' n) ξ * FourierTransform.fourier (g n : R3 → ℂ) ξ *
              star (FourierTransform.fourier (φs_sc : R3 → ℂ) ξ))
            rw [norm_mul, norm_mul, norm_schrodMult, one_mul, norm_star] at hre
            dsimp only [schrodMult] at hre
            have hab : ‖FourierTransform.fourier (g n : R3 → ℂ) ξ‖ * ‖FourierTransform.fourier (φs_sc : R3 → ℂ) ξ‖ ≤
                (1 / 2 : ℝ) * (‖FourierTransform.fourier (g n : R3 → ℂ) ξ‖ ^ 2 + ‖FourierTransform.fourier (φs_sc : R3 → ℂ) ξ‖ ^ 2) := by
              nlinarith [sq_nonneg (‖FourierTransform.fourier (g n : R3 → ℂ) ξ‖ - ‖FourierTransform.fourier (φs_sc : R3 → ℂ) ξ‖)]
            have hmul := mul_le_mul_of_nonneg_left (hre.trans hab) (sq_nonneg ‖ξ‖)
            dsimp only [Pi.add_apply]; linarith only [hmul]
        unfold h1Inner W0Int
        rw [hφs_eq, ← integral_sub (h1Inner_integrable (g n) (ψ n)) hint_W]
        simp_rw [hDξ_eq]
        have hint_sub : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * (FourierTransform.fourier (g n : R3 → ℂ) ξ * star (Dξ ξ)).re) volume := by
          simp_rw [← hDξ_eq]; exact (h1Inner_integrable (g n) (ψ n)).sub hint_W
        have hint_rhs : Integrable (fun ξ : R3 =>
            (1 / (2 * c)) * (‖ξ‖ ^ 2 * ‖FourierTransform.fourier (g n : R3 → ℂ) ξ‖ ^ 2) +
            (c / 2) * (‖ξ‖ ^ 2 * ‖Dξ ξ‖ ^ 2)) volume :=
          ((freq_kin_integrable (g n)).const_mul _).add (hDξ_int.const_mul _)
        have hmono := (norm_integral_le_integral_norm _).trans (integral_mono hint_sub.norm hint_rhs fun ξ => ?_)
        · rw [integral_add ((freq_kin_integrable (g n)).const_mul _) (hDξ_int.const_mul _),
            integral_const_mul, integral_const_mul] at hmono
          exact hmono
        · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
          have hre : |(FourierTransform.fourier (g n : R3 → ℂ) ξ * star (Dξ ξ)).re| ≤
              ‖FourierTransform.fourier (g n : R3 → ℂ) ξ‖ * ‖Dξ ξ‖ := by
            calc _ ≤ ‖FourierTransform.fourier (g n : R3 → ℂ) ξ * star (Dξ ξ)‖ := Complex.abs_re_le_norm _
              _ = ‖FourierTransform.fourier (g n : R3 → ℂ) ξ‖ * ‖Dξ ξ‖ := by rw [norm_mul, norm_star]
          have hq : 0 ≤ (‖FourierTransform.fourier (g n : R3 → ℂ) ξ‖ / Real.sqrt c - Real.sqrt c * ‖Dξ ξ‖) ^ 2 := sq_nonneg _
          have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
          have hcsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
          have hid : (‖FourierTransform.fourier (g n : R3 → ℂ) ξ‖ / Real.sqrt c - Real.sqrt c * ‖Dξ ξ‖) ^ 2 =
              2 * ((1 / (2 * c)) * ‖FourierTransform.fourier (g n : R3 → ℂ) ξ‖ ^ 2) -
              2 * (‖FourierTransform.fourier (g n : R3 → ℂ) ξ‖ * ‖Dξ ξ‖) +
              2 * ((c / 2) * ‖Dξ ξ‖ ^ 2) := by field_simp [hsc, hc.ne']; rw [hcsq]; ring
          have hstep : ‖FourierTransform.fourier (g n : R3 → ℂ) ξ‖ * ‖Dξ ξ‖ ≤
              (1 / (2 * c)) * ‖FourierTransform.fourier (g n : R3 → ℂ) ξ‖ ^ 2 + (c / 2) * ‖Dξ ξ‖ ^ 2 := by
            linarith only [hq, hid]
          have hmul := mul_le_mul_of_nonneg_left (hre.trans hstep) (sq_nonneg ‖ξ‖)
          linarith only [hmul]
      have hg_le : h1NormSq (g n) ≤ E_b := le_trans (plancherel_kinetic_le_energy_lp (g n)) (hgE n)
      rw [hDξ_val] at hcs
      exact hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hg_le) (Real.sqrt_le_sqrt htri)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg E_b))
    -- Take limit j → ∞: h1NormSq φ ≤ √E_b * √(2 * δ_tgt) ≤ (1/2) * h1NormSq φ, contradiction!

    -- Take limit j → ∞: (1/2) * h1NormSq φ ≤ √E_b * √(2 * δ_tgt) ≤ (1/4) * h1NormSq φ, contradiction!
    have hrhs_lim : Tendsto (fun j => Real.sqrt E_b * Real.sqrt (2 * (∫ η : R3, ‖η‖ ^ 2 * ‖H_j j η - H₀ η‖ ^ 2) +
        2 * (∫ η : R3, ‖η‖ ^ 2 * ‖H₀ η - Fstar_fun η‖ ^ 2))) atTop
        (𝓝 (Real.sqrt E_b * Real.sqrt (2 * 0 + 2 * (∫ η : R3, ‖η‖ ^ 2 * ‖H₀ η - Fstar_fun η‖ ^ 2)))) :=
      tendsto_const_nhds.mul ((Real.continuous_sqrt.tendsto _).comp
        ((tendsto_const_nhds.mul hHj_lim).add tendsto_const_nhds))
    have hev_le : ∀ᶠ j in atTop,
        (1 / 2 : ℝ) * h1NormSq φ ≤
          Real.sqrt E_b * Real.sqrt (2 * (∫ η : R3, ‖η‖ ^ 2 * ‖H_j j η - H₀ η‖ ^ 2) +
            2 * (∫ η : R3, ‖η‖ ^ 2 * ‖H₀ η - Fstar_fun η‖ ^ 2)) := by
      filter_upwards [Filter.eventually_ge_atTop (max N₁ N₂)] with j hj
      exact (hlb_diff j hj).trans (hdiff_bound j)
    have hlim_le := ge_of_tendsto hrhs_lim hev_le
    rw [mul_zero, zero_add] at hlim_le
    have hsq_lt : Real.sqrt E_b * Real.sqrt (2 * ∫ η : R3, ‖η‖ ^ 2 * ‖H₀ η - Fstar_fun η‖ ^ 2) < (1 / 2 : ℝ) * h1NormSq φ := by
      have h1 : 2 * ∫ η : R3, ‖η‖ ^ 2 * ‖H₀ η - Fstar_fun η‖ ^ 2 < 2 * δ_tgt := by linarith only [hH₀_diff_lt]
      have h2 : E_b * (2 * ∫ η : R3, ‖η‖ ^ 2 * ‖H₀ η - Fstar_fun η‖ ^ 2) < ((1 / 2 : ℝ) * h1NormSq φ) ^ 2 := by
        have hm := mul_lt_mul_of_pos_left h1 hEb
        have h3 : E_b * (2 * δ_tgt) ≤ (h1NormSq φ) ^ 2 / 16 := by
          dsimp only [δ_tgt]
          have hdiv : E_b / (E_b + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          calc E_b * (2 * ((h1NormSq φ) ^ 2 / (32 * (E_b + 1))))
              = (E_b / (E_b + 1)) * ((h1NormSq φ) ^ 2 / 16) := by field_simp [show E_b + 1 ≠ 0 by linarith]; ring
            _ ≤ 1 * ((h1NormSq φ) ^ 2 / 16) := mul_le_mul_of_nonneg_right hdiv (by positivity)
            _ = (h1NormSq φ) ^ 2 / 16 := one_mul _
        have hpos2 : 0 < (h1NormSq φ) ^ 2 := sq_pos_of_pos hφ_pos
        linarith only [hm, h3, hpos2]
      rw [← Real.sqrt_mul hEb.le]
      have hs := Real.sqrt_lt_sqrt (by positivity) h2
      rwa [Real.sqrt_sq (by positivity : 0 ≤ (1 / 2 : ℝ) * h1NormSq φ)] at hs
    linarith only [hlim_le, hsq_lt]
  refine ⟨horth, ?_⟩
  obtain ⟨ρ₂, hρ₂, hW_g_χ⟩ := hW_g
  set ρ'' : ℝ := (ρ₂ + Real.sqrt η / 4) / 2
  have hρ''_lt : ρ'' < Real.sqrt η / 4 := by dsimp only [ρ'']; linarith
  have hρ''_gt : ρ₂ < ρ'' := by dsimp only [ρ'']; linarith
  refine ⟨ρ'', hρ''_lt, fun χ => ?_⟩
  obtain ⟨N₁, hN₁⟩ := hW_g_χ χ
  rcases eq_or_lt_of_le (h1NormSq_nonneg χ) with hχ0 | hχ_pos
  · refine ⟨N₁, fun n hn => ?_⟩
    rw [W0Int_sub_left, W0Int_eq_zero_of_h1NormSq_zero (ψ n) χ (hlam' n) (x' n) (τ' n) hχ0.symm, sub_zero]
    have h1 := hN₁ n hn
    rw [← hχ0, Real.sqrt_zero, mul_zero] at h1 ⊢
    exact h1
  · have hδ_pos : 0 < (ρ'' - ρ₂) * Real.sqrt (h1NormSq χ) := mul_pos (by linarith) (Real.sqrt_pos.mpr hχ_pos)
    have hψ_lim := W0Int_orth_tendsto_zero φ χ ψ lam lam' x x' τ τ' hψ hlam' horth
    rw [Metric.tendsto_atTop] at hψ_lim
    obtain ⟨N₂, hN₂⟩ := hψ_lim ((ρ'' - ρ₂) * Real.sqrt (h1NormSq χ)) hδ_pos
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
    have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
    rw [Real.dist_eq, sub_zero] at h2
    rw [W0Int_sub_left]
    have htri : |W0Int (g n) (lam' n) (x' n) (τ' n) χ - W0Int (ψ n) (lam' n) (x' n) (τ' n) χ| ≤
        |W0Int (g n) (lam' n) (x' n) (τ' n) χ| + |W0Int (ψ n) (lam' n) (x' n) (τ' n) χ| := abs_sub _ _
    linarith only [htri, h1, h2]
-- =========================================================================
-- Section: Fourier Rellich-Kondrachov on Closed Balls + L^6 Decoupling
-- =========================================================================

lemma contDiff_annular_inv_norm_sq {δ L : ℝ} (hδ : 0 < δ) (hL : 2 * δ < L) :
    let c₁ : ContDiffBump (0 : R3) := ⟨δ, 2 * δ, hδ, by linarith⟩
    let c₂ : ContDiffBump (0 : R3) := ⟨L, 2 * L, by linarith, by linarith⟩
    ContDiff ℝ (⊤ : ℕ∞) (fun η : R3 => ((c₂ η * (1 - c₁ η) * (‖η‖ ^ 2)⁻¹ : ℝ) : ℂ)) := by
  intro c₁ c₂
  refine Complex.ofRealCLM.contDiff.comp ?_
  rw [contDiff_iff_contDiffAt]
  intro η
  by_cases hη : ‖η‖ < δ
  · have hev : (fun ζ : R3 => c₂ ζ * (1 - c₁ ζ) * (‖ζ‖ ^ 2)⁻¹) =ᶠ[𝓝 η] (fun _ => (0 : ℝ)) := by
      have hopen : IsOpen (Metric.ball (0 : R3) δ) := Metric.isOpen_ball
      have hmem : η ∈ Metric.ball (0 : R3) δ := by simpa [Metric.mem_ball, dist_zero_right] using hη
      filter_upwards [hopen.mem_nhds hmem] with ζ hζ
      have h1 : c₁ ζ = 1 := c₁.one_of_mem_closedBall (Metric.ball_subset_closedBall hζ)
      simp [h1]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · push Not at hη
    have hnz : ‖η‖ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le hδ hη))
    have hc1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun ζ : R3 => c₂ ζ * (1 - c₁ ζ)) η :=
      (c₂.contDiff.contDiffAt).mul (contDiffAt_const.sub c₁.contDiff.contDiffAt)
    have hc2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun ζ : R3 => (‖ζ‖ ^ 2)⁻¹) η :=
      ((contDiff_norm_sq ℝ).of_le le_top).contDiffAt.inv hnz
    exact hc1.mul hc2

set_option maxHeartbeats 800000 in
lemma rellich_ball_L2_tendsto_zero (E_b R : ℝ) (hEb : 0 < E_b) (hR : 0 < R)
    (w : ℕ → SchwartzMap R3 ℂ)
    (hwE : ∀ n, NLSCritical.energy (w n) ≤ E_b)
    (hW0 : ∀ χ : SchwartzMap R3 ℂ, Tendsto (fun n => h1Inner (w n) χ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z in Metric.closedBall (0 : R3) R, ‖(w n : R3 → ℂ) z‖ ^ 2) atTop (𝓝 0) := by
  let b : ContDiffBump (0 : R3) := ⟨R, 2 * R, hR, by linarith⟩
  let v : ℕ → SchwartzMap R3 ℂ := fun n =>
    ((b.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right).toSchwartzMap
      ((Complex.ofRealCLM.contDiff.comp b.contDiff).mul (w n).smooth')
  have hv_apply : ∀ n z, (v n : R3 → ℂ) z = ((b z : ℝ) : ℂ) * (w n : R3 → ℂ) z := fun _ _ => rfl
  -- Volume of closedBall 0 (2*R) is finite
  set V2R : ℝ := (volume (Metric.closedBall (0 : R3) (2 * R))).toReal
  have hV2R_lt : volume (Metric.closedBall (0 : R3) (2 * R)) < ⊤ := measure_closedBall_lt_top
  have hV2R_nn : 0 ≤ V2R := ENNReal.toReal_nonneg
  -- Step 1: Uniform bound on ‖∇ b‖
  have hdb_bdd : ∃ M_b : ℝ, 0 ≤ M_b ∧ ∀ (j : Fin 3) (z : R3), ‖fderiv ℝ (fun y : R3 => (b y : ℝ)) z (single j 1)‖ ≤ M_b := by
    have hcont : Continuous (fun z : R3 => ‖fderiv ℝ (fun y : R3 => (b y : ℝ)) z‖) :=
      ((b.contDiff (n := (⊤ : ℕ∞))).continuous_fderiv (by simp)).norm
    have hsupp : HasCompactSupport (fun z : R3 => ‖fderiv ℝ (fun y : R3 => (b y : ℝ)) z‖) :=
      (b.hasCompactSupport.fderiv ℝ).norm
    obtain ⟨z₀, hz₀⟩ := hcont.exists_forall_ge_of_hasCompactSupport hsupp
    refine ⟨‖fderiv ℝ (fun y : R3 => (b y : ℝ)) z₀‖, norm_nonneg _, fun j z => ?_⟩
    calc ‖fderiv ℝ (fun y : R3 => (b y : ℝ)) z (single j 1)‖
        ≤ ‖fderiv ℝ (fun y : R3 => (b y : ℝ)) z‖ * ‖single j (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (fun y : R3 => (b y : ℝ)) z‖ := by rw [EuclideanSpace.norm_single, Real.norm_eq_abs, abs_one, mul_one]
      _ ≤ ‖fderiv ℝ (fun y : R3 => (b y : ℝ)) z₀‖ := hz₀ z
  obtain ⟨M_b, hMb_nn, hMb⟩ := hdb_bdd
  -- Step 2: Uniform bound on h1NormSq (v n) ≤ C₁
  set C₁ : ℝ := 2 * (3 * M_b ^ 2 * (V2R + 6 * E_b) + 2 * E_b)
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hv_h1 : ∀ n, h1NormSq (v n) ≤ C₁ := fun n => by
    have hkin := plancherel_kinetic_exact (v n)
    have h4pi : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hgrad_le : ∫ z : R3, (∑ j : Fin 3, ‖fderiv ℝ (v n : R3 → ℂ) z (single j 1)‖ ^ 2) ≤ C₁ := by
      have hpt : ∀ z : R3, (∑ j : Fin 3, ‖fderiv ℝ (v n : R3 → ℂ) z (single j 1)‖ ^ 2) ≤
          (6 * M_b ^ 2) * Set.indicator (Metric.closedBall (0 : R3) (2 * R)) (fun z => (1 : ℝ) + ‖(w n : R3 → ℂ) z‖ ^ 6) z +
          2 * (∑ j : Fin 3, ‖fderiv ℝ (w n : R3 → ℂ) z (single j 1)‖ ^ 2) := fun z => by
        have hfd : ∀ j : Fin 3, fderiv ℝ (v n : R3 → ℂ) z (single j 1) =
            ((fderiv ℝ (fun y : R3 => (b y : ℝ)) z (single j 1) : ℝ) : ℂ) * (w n : R3 → ℂ) z +
            ((b z : ℝ) : ℂ) * fderiv ℝ (w n : R3 → ℂ) z (single j 1) := fun j => by
          have hd1 : HasFDerivAt (fun y : R3 => ((b y : ℝ) : ℂ))
              (Complex.ofRealCLM.comp (fderiv ℝ (fun y : R3 => (b y : ℝ)) z)) z :=
            (Complex.ofRealCLM.hasFDerivAt).comp z ((b.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) z).hasFDerivAt
          have hd2 : HasFDerivAt (w n : R3 → ℂ) (fderiv ℝ (w n : R3 → ℂ) z) z :=
            ((w n).smooth'.differentiable (by decide) z).hasFDerivAt
          have hprod := hd1.mul hd2
          have heq : (v n : R3 → ℂ) = (fun y => ((b y : ℝ) : ℂ)) * (w n : R3 → ℂ) := funext (hv_apply n)
          rw [heq, hprod.fderiv]
          simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
            ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
          ring
        have hterm : ∀ j : Fin 3, ‖fderiv ℝ (v n : R3 → ℂ) z (single j 1)‖ ^ 2 ≤
            2 * M_b ^ 2 * Set.indicator (Metric.closedBall (0 : R3) (2 * R)) (fun z => (1 : ℝ) + ‖(w n : R3 → ℂ) z‖ ^ 6) z +
            2 * ‖fderiv ℝ (w n : R3 → ℂ) z (single j 1)‖ ^ 2 := fun j => by
          rw [hfd j]
          by_cases hz : z ∈ Metric.closedBall (0 : R3) (2 * R)
          · rw [Set.indicator_of_mem hz]
            have h1 : ‖((fderiv ℝ (fun y : R3 => (b y : ℝ)) z (single j 1) : ℝ) : ℂ) * (w n : R3 → ℂ) z +
                ((b z : ℝ) : ℂ) * fderiv ℝ (w n : R3 → ℂ) z (single j 1)‖ ≤
                M_b * ‖(w n : R3 → ℂ) z‖ + ‖fderiv ℝ (w n : R3 → ℂ) z (single j 1)‖ := by
              refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
              · rw [norm_mul, Complex.norm_real]
                exact mul_le_mul_of_nonneg_right (hMb j z) (norm_nonneg _)
              · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (b.nonneg' z)]
                calc b z * ‖fderiv ℝ (w n : R3 → ℂ) z (single j 1)‖
                    ≤ 1 * ‖fderiv ℝ (w n : R3 → ℂ) z (single j 1)‖ := mul_le_mul_of_nonneg_right b.le_one (norm_nonneg _)
                  _ = _ := one_mul _
            have h2 : (M_b * ‖(w n : R3 → ℂ) z‖ + ‖fderiv ℝ (w n : R3 → ℂ) z (single j 1)‖) ^ 2 ≤
                2 * M_b ^ 2 * ‖(w n : R3 → ℂ) z‖ ^ 2 + 2 * ‖fderiv ℝ (w n : R3 → ℂ) z (single j 1)‖ ^ 2 := by
              nlinarith [sq_nonneg (M_b * ‖(w n : R3 → ℂ) z‖ - ‖fderiv ℝ (w n : R3 → ℂ) z (single j 1)‖)]
            have hpow : ‖(w n : R3 → ℂ) z‖ ^ 2 ≤ 1 + ‖(w n : R3 → ℂ) z‖ ^ 6 := by
              rcases le_total ‖(w n : R3 → ℂ) z‖ 1 with hle | hge
              · nlinarith [norm_nonneg ((w n : R3 → ℂ) z), pow_nonneg (norm_nonneg ((w n : R3 → ℂ) z)) 6]
              · have h3 : ‖(w n : R3 → ℂ) z‖ ^ 2 ≤ ‖(w n : R3 → ℂ) z‖ ^ 6 := by
                  have h4 : (1 : ℝ) ≤ ‖(w n : R3 → ℂ) z‖ ^ 4 := one_le_pow₀ hge
                  nlinarith [sq_nonneg ‖(w n : R3 → ℂ) z‖]
                linarith only [h3]
            have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
            have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 2 * M_b ^ 2)
            linarith only [hsq, h2, hmul]
          · -- Outside closedBall 0 (2*R): b is identically 0 in a neighborhood, so b z = 0 and fderiv b z = 0!
            have hopen : IsOpen (Metric.closedBall (0 : R3) (2 * R))ᶜ := Metric.isClosed_closedBall.isOpen_compl
            have hev : (fun y : R3 => (b y : ℝ)) =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
              filter_upwards [hopen.mem_nhds hz] with y hy
              have hgt : 2 * R < dist y 0 := by simpa [Metric.mem_closedBall, not_le] using hy
              exact b.zero_of_le_dist hgt.le
            have hbz : b z = 0 := hev.self_of_nhds
            have hdbz : fderiv ℝ (fun y : R3 => (b y : ℝ)) z = 0 := by
              rw [hev.fderiv_eq]; exact fderiv_const_apply 0
            rw [hbz, hdbz]; simp only [ContinuousLinearMap.zero_apply, Complex.ofReal_zero, zero_mul, add_zero, norm_zero, zero_pow two_ne_zero]
            have hi : 0 ≤ Set.indicator (Metric.closedBall (0 : R3) (2 * R)) (fun z => (1 : ℝ) + ‖(w n : R3 → ℂ) z‖ ^ 6) z := Set.indicator_nonneg (fun _ _ => by positivity) _
            positivity
        have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hsum
        push_cast at hsum; linarith only [hsum]
      have hdv_int : Integrable (fun z : R3 => ∑ j : Fin 3, ‖fderiv ℝ (v n : R3 → ℂ) z (single j 1)‖ ^ 2) volume :=
        integrable_finsetSum Finset.univ fun j _ =>
          ((SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ (v n))).memLp 2 volume).norm.integrable_sq
      have hdw_int : Integrable (fun z : R3 => ∑ j : Fin 3, ‖fderiv ℝ (w n : R3 → ℂ) z (single j 1)‖ ^ 2) volume :=
        integrable_finsetSum Finset.univ fun j _ =>
          ((SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ (w n))).memLp 2 volume).norm.integrable_sq
      have hw6_int : Integrable (fun z : R3 => ‖(w n : R3 → ℂ) z‖ ^ 6) volume :=
        ((w n).memLp 6 volume).integrable_norm_pow (by norm_num)
      have hind_int : Integrable (fun z : R3 => Set.indicator (Metric.closedBall (0 : R3) (2 * R)) (fun z => (1 : ℝ) + ‖(w n : R3 → ℂ) z‖ ^ 6) z) volume := by
        have h1 : IntegrableOn (fun _ : R3 => (1 : ℝ)) (Metric.closedBall (0 : R3) (2 * R)) volume :=
          integrableOn_const (C := (1 : ℝ)) (hs := hV2R_lt.ne)
        exact (integrable_indicator_iff measurableSet_closedBall).mpr (h1.add hw6_int.integrableOn)
      have hrhs_v : Integrable (fun z : R3 => (6 * M_b ^ 2) * Set.indicator (Metric.closedBall (0 : R3) (2 * R)) (fun z => (1 : ℝ) + ‖(w n : R3 → ℂ) z‖ ^ 6) z + 2 * (∑ j : Fin 3, ‖fderiv ℝ (w n : R3 → ℂ) z (single j 1)‖ ^ 2)) volume := (hind_int.const_mul _).add (hdw_int.const_mul 2)
      have hmono := integral_mono hdv_int hrhs_v hpt
      rw [integral_add (hind_int.const_mul _) (hdw_int.const_mul 2), integral_const_mul, integral_const_mul] at hmono
      have hind_val : ∫ z : R3, Set.indicator (Metric.closedBall (0 : R3) (2 * R)) (fun z => (1 : ℝ) + ‖(w n : R3 → ℂ) z‖ ^ 6) z ≤
          V2R + 6 * E_b := by
        rw [integral_indicator measurableSet_closedBall,
          integral_add (integrableOn_const (C := (1 : ℝ)) (hs := hV2R_lt.ne)) hw6_int.integrableOn,
          setIntegral_const, Measure.real_def, smul_eq_mul, mul_one]
        have h6 : ∫ z in Metric.closedBall (0 : R3) (2 * R), ‖(w n : R3 → ℂ) z‖ ^ 6 ≤ ∫ z : R3, ‖(w n : R3 → ℂ) z‖ ^ 6 :=
          setIntegral_le_integral hw6_int (of_forall fun _ => by positivity)
        have hE := energy_eq_h1_plus_L6 (w n)
        have h6E : ∫ z : R3, ‖(w n : R3 → ℂ) z‖ ^ 6 ≤ 6 * E_b := by
          have hkin_nn : 0 ≤ 2 * Real.pi ^ 2 * h1NormSq (w n) := mul_nonneg (by positivity) (h1NormSq_nonneg (w n))
          have := hwE n; linarith
        linarith only [h6, h6E]
      have hgrad_w : ∫ z : R3, ∑ j : Fin 3, ‖fderiv ℝ (w n : R3 → ℂ) z (single j 1)‖ ^ 2 ≤ 2 * E_b := by
        rw [plancherel_kinetic_exact (w n)]
        have hE := energy_eq_h1_plus_L6 (w n)
        have h6nn : 0 ≤ ∫ z : R3, ‖(w n : R3 → ℂ) z‖ ^ 6 := integral_nonneg fun _ => by positivity
        have := hwE n; linarith
      dsimp only [C₁]
      nlinarith only [hmono, hind_val, hgrad_w, sq_nonneg M_b]
    have hnn := h1NormSq_nonneg (v n)
    nlinarith only [hkin, h4pi, hgrad_le, hnn]
  -- Step 3: Uniform L^∞ bound on fourier (v n)
  set C₂ : ℝ := V2R + 6 * E_b
  have hC₂_nn : 0 ≤ C₂ := by positivity
  have hFv_bdd : ∀ n ξ, ‖FourierTransform.fourier (v n : R3 → ℂ) ξ‖ ≤ C₂ := fun n ξ => by
    rw [Real.fourier_eq]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hw6_int : Integrable (fun z : R3 => ‖(w n : R3 → ℂ) z‖ ^ 6) volume :=
      ((w n).memLp 6 volume).integrable_norm_pow (by norm_num)
    have hind_int : Integrable (fun z : R3 => Set.indicator (Metric.closedBall (0 : R3) (2 * R)) (fun z => (1 : ℝ) + ‖(w n : R3 → ℂ) z‖ ^ 6) z) volume :=
      (integrable_indicator_iff measurableSet_closedBall).mpr ((integrableOn_const (C := (1 : ℝ)) (hs := hV2R_lt.ne)).add hw6_int.integrableOn)
    have hv_norm_int : Integrable (fun z : R3 => ‖Real.fourierChar (-inner ℝ z ξ) • (v n : R3 → ℂ) z‖) volume := by
      refine (v n).integrable.norm.congr (of_forall fun z => ?_)
      dsimp only; rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul]
    have hmono := integral_mono hv_norm_int hind_int fun z => by
      rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul, hv_apply n z,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (b.nonneg' z)]
      by_cases hz : z ∈ Metric.closedBall (0 : R3) (2 * R)
      · rw [Set.indicator_of_mem hz]
        have h1 : b z * ‖(w n : R3 → ℂ) z‖ ≤ ‖(w n : R3 → ℂ) z‖ := by
          calc b z * ‖(w n : R3 → ℂ) z‖ ≤ 1 * ‖(w n : R3 → ℂ) z‖ := mul_le_mul_of_nonneg_right b.le_one (norm_nonneg _)
            _ = _ := one_mul _
        have h2 : ‖(w n : R3 → ℂ) z‖ ≤ 1 + ‖(w n : R3 → ℂ) z‖ ^ 6 := by
          rcases le_total ‖(w n : R3 → ℂ) z‖ 1 with hle | hge
          · linarith [pow_nonneg (norm_nonneg ((w n : R3 → ℂ) z)) 6]
          · have h5 : (1 : ℝ) ≤ ‖(w n : R3 → ℂ) z‖ ^ 5 := one_le_pow₀ hge
            nlinarith [norm_nonneg ((w n : R3 → ℂ) z)]
        linarith only [h1, h2]
      · have hgt : 2 * R < dist z 0 := by simpa [Metric.mem_closedBall, not_le] using hz
        rw [b.zero_of_le_dist hgt.le, zero_mul]
        exact Set.indicator_nonneg (fun _ _ => by positivity) _
    refine hmono.trans ?_
    have h1_int : IntegrableOn (fun _ : R3 => (1 : ℝ)) (Metric.closedBall (0 : R3) (2 * R)) volume :=
      integrableOn_const (C := (1 : ℝ)) (hs := hV2R_lt.ne)
    rw [integral_indicator measurableSet_closedBall,
      integral_add h1_int hw6_int.integrableOn,
      setIntegral_const, Measure.real_def, smul_eq_mul, mul_one]
    have h6 : ∫ z in Metric.closedBall (0 : R3) (2 * R), ‖(w n : R3 → ℂ) z‖ ^ 6 ≤ ∫ z : R3, ‖(w n : R3 → ℂ) z‖ ^ 6 :=
      setIntegral_le_integral hw6_int (of_forall fun _ => by positivity)
    have hE := energy_eq_h1_plus_L6 (w n)
    have h6E : ∫ z : R3, ‖(w n : R3 → ℂ) z‖ ^ 6 ≤ 6 * E_b := by
      have hkin_nn : 0 ≤ 2 * Real.pi ^ 2 * h1NormSq (w n) := mul_nonneg (by positivity) (h1NormSq_nonneg (w n))
      have := hwE n; linarith
    dsimp only [C₂]; linarith only [h6, h6E]
  -- Step 4: Pointwise convergence fourier (v n) ξ → 0 for every ξ : R3
  have hFv_pt : ∀ ξ : R3, Tendsto (fun n => ‖FourierTransform.fourier (v n : R3 → ℂ) ξ‖) atTop (𝓝 0) := fun ξ => by
    -- Define compactly supported smooth h_ξ(z) = b(z) * exp(2π i ⟨z, ξ⟩)
    let hξ_fun : R3 → ℂ := fun z => ((b z : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * inner ℝ z ξ : ℝ) * Complex.I)
    have hhξ_supp : HasCompactSupport hξ_fun := (b.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
    have hhξ_cd : ContDiff ℝ (⊤ : ℕ∞) hξ_fun := by
      refine (Complex.ofRealCLM.contDiff.comp b.contDiff).mul ?_
      have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun z : R3 => inner ℝ z ξ) := (((innerSL ℝ).flip ξ).contDiff).of_le le_top
      exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hlin)).mul contDiff_const)
    let hξ : SchwartzMap R3 ℂ := hhξ_supp.toSchwartzMap hhξ_cd
    have hFv_parseval : ∀ n, FourierTransform.fourier (v n : R3 → ℂ) ξ =
        ∫ η : R3, FourierTransform.fourier (w n : R3 → ℂ) η * star (FourierTransform.fourier (hξ : R3 → ℂ) η) := fun n => by
      let uh : L2R3 := (hξ.memLp 2 volume).toLp (hξ : R3 → ℂ)
      let uw : L2R3 := ((w n).memLp 2 volume).toLp (w n : R3 → ℂ)
      have hinner : @inner ℂ L2R3 _ uh uw =
          @inner ℂ L2R3 _ (Lp.fourierTransformₗᵢ R3 ℂ uh) (Lp.fourierTransformₗᵢ R3 ℂ uw) :=
        ((Lp.fourierTransformₗᵢ R3 ℂ).inner_map_map uh uw).symm
      have hlhs : @inner ℂ L2R3 _ uh uw = FourierTransform.fourier (v n : R3 → ℂ) ξ := by
        rw [L2.inner_def, Real.fourier_eq]
        refine integral_congr_ae ?_
        filter_upwards [(hξ.memLp 2 volume).coeFn_toLp, ((w n).memLp 2 volume).coeFn_toLp] with z h1 h2
        rw [RCLike.inner_apply]; dsimp only [uh, uw]; rw [h1, h2]
        change (w n : R3 → ℂ) z * star (hξ_fun z) = Real.fourierChar (-inner ℝ z ξ) • (v n : R3 → ℂ) z
        dsimp only [hξ_fun]
        rw [hv_apply n z, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, star_mul, Complex.star_def,
          Complex.conj_ofReal, ← Complex.exp_conj]
        simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
      have hrhs : @inner ℂ L2R3 _ (Lp.fourierTransformₗᵢ R3 ℂ uh) (Lp.fourierTransformₗᵢ R3 ℂ uw) =
          ∫ η : R3, FourierTransform.fourier (w n : R3 → ℂ) η * star (FourierTransform.fourier (hξ : R3 → ℂ) η) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [fourierL2_eq_ae_fourier hξ.integrable (hξ.memLp 2 volume),
          fourierL2_eq_ae_fourier (w n).integrable ((w n).memLp 2 volume)] with η h1 h2
        rw [RCLike.inner_apply]; dsimp only [uh, uw]; rw [h1, h2]; rfl
      rw [← hlhs, hinner, hrhs]
    obtain ⟨Ch, hCh⟩ := (FourierTransform.fourier hξ).decay' 0 0
    have hCh_nn : 0 ≤ Ch := by have h := hCh 0; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h; exact le_trans (norm_nonneg _) h
    set Lh2 : ℝ := ∫ η : R3, ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖ ^ 2
    have hLh2_nn : 0 ≤ Lh2 := integral_nonneg fun _ => sq_nonneg _
    have hFh_eq : ∀ η, FourierTransform.fourier (hξ : R3 → ℂ) η = (FourierTransform.fourier hξ : SchwartzMap R3 ℂ) η :=
      fun η => (congrFun (SchwartzMap.fourier_coe hξ) η).symm
    have hFh_sq_int : Integrable (fun η : R3 => ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖ ^ 2) volume := by
      simp_rw [hFh_eq]; exact ((FourierTransform.fourier hξ).memLp 2 volume).norm.integrable_sq
    rw [Metric.tendsto_atTop]
    intro δ₀ hδ₀
    -- Choose δ > 0 small and L > 2*δ large
    set A_low : ℝ := Real.exp 1 * (Ch + 1) * Real.sqrt (344 * E_b)
    have hA_pos : 0 < A_low := by positivity
    set δ : ℝ := (δ₀ / (4 * A_low)) ^ 2
    have hδ_pos : 0 < δ := by positivity
    set L : ℝ := max (2 * δ + 1) (2 * (E_b + Lh2 + 1) / δ₀)
    have hL_gt : 2 * δ < L := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hL_pos : 0 < L := lt_trans (by positivity) hL_gt
    let c₁ : ContDiffBump (0 : R3) := ⟨δ, 2 * δ, hδ_pos, by linarith⟩
    let c₂ : ContDiffBump (0 : R3) := ⟨L, 2 * L, hL_pos, by linarith⟩
    let Fcut_fun : R3 → ℂ := fun η => ((c₂ η * (1 - c₁ η) * (‖η‖ ^ 2)⁻¹ : ℝ) : ℂ) * FourierTransform.fourier (hξ : R3 → ℂ) η
    have hFc_supp : HasCompactSupport Fcut_fun := by
      have h1 : HasCompactSupport (fun η : R3 => ((c₂ η * (1 - c₁ η) * (‖η‖ ^ 2)⁻¹ : ℝ) : ℂ)) :=
        (((c₂.hasCompactSupport.mul_right).mul_right).comp_left Complex.ofReal_zero)
      exact h1.mul_right
    have hFc_cd : ContDiff ℝ (⊤ : ℕ∞) Fcut_fun := by
      dsimp only [Fcut_fun]; simp_rw [hFh_eq]
      exact (contDiff_annular_inv_norm_sq hδ_pos hL_gt).mul (FourierTransform.fourier hξ).smooth'
    let Fcut : SchwartzMap R3 ℂ := hFc_supp.toSchwartzMap hFc_cd
    let χ : SchwartzMap R3 ℂ := FourierTransform.fourierInv Fcut
    have hFχ : ∀ η : R3, FourierTransform.fourier (χ : R3 → ℂ) η = Fcut_fun η := fun η => by
      have h1 := congrFun (SchwartzMap.fourier_coe χ) η
      rw [← h1]
      exact congrFun (congrArg DFunLike.coe (FourierInvPair.fourier_fourierInv_eq Fcut)) η
    -- Real and imaginary parts of ∫ ‖η‖^2 * F(w n) * star(F χ) both → 0 by hW0!
    have hre_lim : Tendsto (fun n => h1Inner (w n) χ) atTop (𝓝 0) := hW0 χ
    have him_lim : Tendsto (fun n => h1Inner (w n) ((-Complex.I) • χ)) atTop (𝓝 0) := hW0 ((-Complex.I) • χ)
    have hmain_eq : ∀ n, ∫ η : R3, ((c₂ η * (1 - c₁ η) : ℝ) : ℂ) *
        (FourierTransform.fourier (w n : R3 → ℂ) η * star (FourierTransform.fourier (hξ : R3 → ℂ) η)) =
        ((h1Inner (w n) χ : ℝ) : ℂ) - Complex.I * ((h1Inner (w n) ((-Complex.I) • χ) : ℝ) : ℂ) := fun n => by
      have hpt_c : ∀ η : R3, ((c₂ η * (1 - c₁ η) : ℝ) : ℂ) *
          (FourierTransform.fourier (w n : R3 → ℂ) η * star (FourierTransform.fourier (hξ : R3 → ℂ) η)) =
          ((‖η‖ ^ 2 : ℝ) : ℂ) * (FourierTransform.fourier (w n : R3 → ℂ) η * star (FourierTransform.fourier (χ : R3 → ℂ) η)) := fun η => by
        rw [hFχ η]; dsimp only [Fcut_fun]
        rw [star_mul, Complex.star_def, Complex.conj_ofReal]
        by_cases hη : η = 0
        · subst hη
          have h1 : c₁ 0 = 1 := c₁.one_of_mem_closedBall (Metric.mem_closedBall_self hδ_pos.le)
          simp [h1]
        · have hnz : ‖η‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hη)
          have hnz_c : ((‖η‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnz
          simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_inv]
          field_simp [hnz_c]
      simp_rw [hpt_c]
      have hint_c : Integrable (fun η : R3 => ((‖η‖ ^ 2 : ℝ) : ℂ) *
          (FourierTransform.fourier (w n : R3 → ℂ) η * star (FourierTransform.fourier (χ : R3 → ℂ) η))) volume := by
        have hFw := freq_kin_integrable (w n)
        have hFχk := freq_kin_integrable χ
        have h1 : ∀ η, FourierTransform.fourier (w n : R3 → ℂ) η = (FourierTransform.fourier (w n) : SchwartzMap R3 ℂ) η :=
          fun η => (congrFun (SchwartzMap.fourier_coe (w n)) η).symm
        have h2 : ∀ η, FourierTransform.fourier (χ : R3 → ℂ) η = (FourierTransform.fourier χ : SchwartzMap R3 ℂ) η :=
          fun η => (congrFun (SchwartzMap.fourier_coe χ) η).symm
        refine ((hFw.add hFχk).const_mul (1 / 2 : ℝ)).mono'
          (by simp_rw [h1, h2]; exact ((Complex.ofRealCLM.continuous.comp (continuous_norm.pow 2)).mul
            ((FourierTransform.fourier (w n)).continuous.mul (Complex.continuous_conj.comp (FourierTransform.fourier χ).continuous))).aestronglyMeasurable)
          (of_forall fun η => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_mul, norm_star]
        have hab : ‖FourierTransform.fourier (w n : R3 → ℂ) η‖ * ‖FourierTransform.fourier (χ : R3 → ℂ) η‖ ≤
            (1 / 2 : ℝ) * (‖FourierTransform.fourier (w n : R3 → ℂ) η‖ ^ 2 + ‖FourierTransform.fourier (χ : R3 → ℂ) η‖ ^ 2) := by
          nlinarith [sq_nonneg (‖FourierTransform.fourier (w n : R3 → ℂ) η‖ - ‖FourierTransform.fourier (χ : R3 → ℂ) η‖)]
        have hmul := mul_le_mul_of_nonneg_left hab (sq_nonneg ‖η‖)
        dsimp only [Pi.add_apply]; linarith only [hmul]
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, zero_mul, one_mul, sub_self, sub_zero]
        change Complex.reCLM (∫ η : R3, ((‖η‖ ^ 2 : ℝ) : ℂ) * (FourierTransform.fourier (w n : R3 → ℂ) η * star (FourierTransform.fourier (χ : R3 → ℂ) η))) = _
        rw [← Complex.reCLM.integral_comp_comm hint_c]
        unfold h1Inner; refine integral_congr_ae (of_forall fun η => ?_)
        dsimp only [Complex.reCLM_apply]; rw [Complex.re_ofReal_mul]
      · simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, zero_mul, one_mul, add_zero, zero_add, zero_sub]
        change Complex.imCLM (∫ η : R3, ((‖η‖ ^ 2 : ℝ) : ℂ) * (FourierTransform.fourier (w n : R3 → ℂ) η * star (FourierTransform.fourier (χ : R3 → ℂ) η))) = _
        rw [← Complex.imCLM.integral_comp_comm hint_c]
        unfold h1Inner; rw [← integral_neg]
        refine integral_congr_ae (of_forall fun η => ?_)
        dsimp only [Complex.imCLM_apply]
        have hF_Iχ : FourierTransform.fourier (((-Complex.I) • χ : SchwartzMap R3 ℂ) : R3 → ℂ) η =
            (-Complex.I) * FourierTransform.fourier (χ : R3 → ℂ) η :=
          fourier_schwartz_smul (-Complex.I) χ η
        rw [hF_Iχ, star_mul, Complex.star_def, map_neg, Complex.conj_I, neg_neg, Complex.im_ofReal_mul]
        simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
          Complex.star_def]; ring
    have hmain_lim : Tendsto (fun n => ‖∫ η : R3, ((c₂ η * (1 - c₁ η) : ℝ) : ℂ) *
        (FourierTransform.fourier (w n : R3 → ℂ) η * star (FourierTransform.fourier (hξ : R3 → ℂ) η))‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => (((h1Inner (w n) χ : ℝ) : ℂ) - Complex.I * ((h1Inner (w n) ((-Complex.I) • χ) : ℝ) : ℂ))) atTop (𝓝 0) := by
        simpa using ((Complex.continuous_ofReal.tendsto 0).comp hre_lim).sub
          (tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto 0).comp him_lim))
      simpa only [hmain_eq, norm_zero] using h1.norm
    rw [Metric.tendsto_atTop] at hmain_lim
    obtain ⟨N₀, hN₀⟩ := hmain_lim (δ₀ / 3) (by positivity)
    -- Bound the low-frequency and high-frequency remainders uniformly in n
    obtain ⟨hG_int, hG_le⟩ := gauss_3d_inv_norm_sq_bound (M := 2 * δ) (by positivity)
    have hrem_le : ∀ n, ‖∫ η : R3, ((1 - c₂ η * (1 - c₁ η) : ℝ) : ℂ) *
        (FourierTransform.fourier (w n : R3 → ℂ) η * star (FourierTransform.fourier (hξ : R3 → ℂ) η))‖ ≤
        δ₀ / 4 + δ₀ / 4 := fun n => by
      have hFw_eq : ∀ η, FourierTransform.fourier (w n : R3 → ℂ) η = (FourierTransform.fourier (w n) : SchwartzMap R3 ℂ) η :=
        fun η => (congrFun (SchwartzMap.fourier_coe (w n)) η).symm
      have hint_prod : Integrable (fun η : R3 => ‖FourierTransform.fourier (w n : R3 → ℂ) η‖ * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖) volume := by
        obtain ⟨Cw, hCw⟩ := (FourierTransform.fourier (w n)).decay' 0 0
        refine ((FourierTransform.fourier hξ).integrable.norm.const_mul Cw).mono'
          (by simp_rw [hFw_eq, hFh_eq]; exact ((FourierTransform.fourier (w n)).continuous.norm.mul (FourierTransform.fourier hξ).continuous.norm).aestronglyMeasurable)
          (of_forall fun η => ?_)
        rw [Real.norm_of_nonneg (by positivity), hFw_eq, hFh_eq]
        have hb : ‖(FourierTransform.fourier (w n) : SchwartzMap R3 ℂ) η‖ ≤ Cw := by
          have h := hCw η; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h; exact h
        exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
      have h1 : ‖∫ η : R3, ((1 - c₂ η * (1 - c₁ η) : ℝ) : ℂ) *
          (FourierTransform.fourier (w n : R3 → ℂ) η * star (FourierTransform.fourier (hξ : R3 → ℂ) η))‖ ≤
          ∫ η : R3, c₁ η * (‖FourierTransform.fourier (w n : R3 → ℂ) η‖ * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖) +
          (1 - c₂ η) * (‖FourierTransform.fourier (w n : R3 → ℂ) η‖ * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖) := by
        refine (norm_integral_le_integral_norm _).trans ?_
        have hint_a : Integrable (fun η : R3 => c₁ η * (‖FourierTransform.fourier (w n : R3 → ℂ) η‖ * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖)) volume :=
          hint_prod.mono' (c₁.continuous.aestronglyMeasurable.mul hint_prod.aestronglyMeasurable) (of_forall fun η => by
            rw [Real.norm_of_nonneg (mul_nonneg (c₁.nonneg' η) (by positivity))]
            calc c₁ η * (‖FourierTransform.fourier (w n : R3 → ℂ) η‖ * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖)
                ≤ 1 * _ := mul_le_mul_of_nonneg_right c₁.le_one (by positivity)
              _ = _ := one_mul _)
        have hint_b : Integrable (fun η : R3 => (1 - c₂ η) * (‖FourierTransform.fourier (w n : R3 → ℂ) η‖ * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖)) volume :=
          hint_prod.mono' ((continuous_const.sub c₂.continuous).aestronglyMeasurable.mul hint_prod.aestronglyMeasurable) (of_forall fun η => by
            rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr c₂.le_one) (by positivity))]
            calc (1 - c₂ η) * (‖FourierTransform.fourier (w n : R3 → ℂ) η‖ * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖)
                ≤ 1 * _ := mul_le_mul_of_nonneg_right (by linarith [c₂.nonneg' η]) (by positivity)
              _ = _ := one_mul _)
        have hint_lhs : Integrable (fun η : R3 => ‖((1 - c₂ η * (1 - c₁ η) : ℝ) : ℂ) *
            (FourierTransform.fourier (w n : R3 → ℂ) η * star (FourierTransform.fourier (hξ : R3 → ℂ) η))‖) volume := by
          refine hint_prod.mono' ?_ (of_forall fun η => ?_)
          · simp_rw [hFw_eq, hFh_eq]
            exact ((Complex.ofRealCLM.continuous.comp (continuous_const.sub (c₂.continuous.mul (continuous_const.sub c₁.continuous)))).mul
              ((FourierTransform.fourier (w n)).continuous.mul (Complex.continuous_conj.comp (FourierTransform.fourier hξ).continuous))).norm.aestronglyMeasurable
          · rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
            have h01 : 0 ≤ 1 - c₂ η * (1 - c₁ η) ∧ 1 - c₂ η * (1 - c₁ η) ≤ 1 := by
              have h11 : 0 ≤ 1 - c₁ η := sub_nonneg.mpr c₁.le_one
              have h12 : 1 - c₁ η ≤ 1 := by linarith [c₁.nonneg' η]
              constructor
              · nlinarith [c₂.nonneg' η, c₂.le_one (x := η)]
              · nlinarith [c₂.nonneg' η, c₂.le_one (x := η)]
            rw [abs_of_nonneg h01.1]
            calc (1 - c₂ η * (1 - c₁ η)) * (‖FourierTransform.fourier (w n : R3 → ℂ) η‖ * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖)
                ≤ 1 * _ := mul_le_mul_of_nonneg_right h01.2 (by positivity)
              _ = _ := one_mul _
        refine integral_mono hint_lhs (hint_a.add hint_b) fun η => ?_
        rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
        have h01 : 0 ≤ 1 - c₂ η * (1 - c₁ η) := by nlinarith [c₁.nonneg' η, c₁.le_one (x := η), c₂.nonneg' η, c₂.le_one (x := η)]
        rw [abs_of_nonneg h01]
        have hle_c : 1 - c₂ η * (1 - c₁ η) ≤ c₁ η + (1 - c₂ η) := by
          nlinarith [c₁.nonneg' η, c₁.le_one (x := η), c₂.nonneg' η, c₂.le_one (x := η)]
        have hmul := mul_le_mul_of_nonneg_right hle_c (by positivity : 0 ≤ ‖FourierTransform.fourier (w n : R3 → ℂ) η‖ * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖)
        dsimp only [Pi.add_apply]; linarith only [hmul]
      -- Split sum integral
      have hint_a : Integrable (fun η : R3 => c₁ η * (‖FourierTransform.fourier (w n : R3 → ℂ) η‖ * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖)) volume :=
        hint_prod.mono' (c₁.continuous.aestronglyMeasurable.mul hint_prod.aestronglyMeasurable) (of_forall fun η => by
          rw [Real.norm_of_nonneg (mul_nonneg (c₁.nonneg' η) (by positivity))]
          calc c₁ η * (‖FourierTransform.fourier (w n : R3 → ℂ) η‖ * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖)
              ≤ 1 * _ := mul_le_mul_of_nonneg_right c₁.le_one (by positivity)
            _ = _ := one_mul _)
      have hint_b : Integrable (fun η : R3 => (1 - c₂ η) * (‖FourierTransform.fourier (w n : R3 → ℂ) η‖ * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖)) volume :=
        hint_prod.mono' ((continuous_const.sub c₂.continuous).aestronglyMeasurable.mul hint_prod.aestronglyMeasurable) (of_forall fun η => by
          rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr c₂.le_one) (by positivity))]
          calc (1 - c₂ η) * (‖FourierTransform.fourier (w n : R3 → ℂ) η‖ * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖)
              ≤ 1 * _ := mul_le_mul_of_nonneg_right (by linarith [c₂.nonneg' η]) (by positivity)
            _ = _ := one_mul _)
      rw [integral_add hint_a hint_b] at h1
      refine h1.trans (add_le_add ?_ ?_)
      · -- Low-frequency piece ≤ δ₀ / 4 via gauss_3d_inv_norm_sq_bound!
        have hzero_ae : ∀ᵐ η : R3 ∂volume, η ≠ 0 := by
          rw [ae_iff]; have : {η : R3 | ¬ η ≠ 0} = {(0 : R3)} := by ext η; simp
          rw [this]; exact measure_singleton 0
        have ham : ∀ t > (0 : ℝ), ∫ η : R3, c₁ η * (‖FourierTransform.fourier (w n : R3 → ℂ) η‖ * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖) ≤
            (1 / (2 * t)) * ((Real.exp 1 * (Ch + 1)) ^ 2 * (344 * δ)) + (t / 2) * E_b := fun t ht => by
          have hpt_ae : ∀ᵐ η : R3 ∂volume,
              c₁ η * (‖FourierTransform.fourier (w n : R3 → ℂ) η‖ * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖) ≤
              (1 / (2 * t)) * ((Real.exp 1 * (Ch + 1)) ^ 2 * (Real.exp (-(2 * ‖η‖ ^ 2 / (2 * δ) ^ 2)) * (‖η‖ ^ 2)⁻¹)) +
              (t / 2) * (‖η‖ ^ 2 * ‖FourierTransform.fourier (w n : R3 → ℂ) η‖ ^ 2) := by
            filter_upwards [hzero_ae] with η hη
            have hn_pos : 0 < ‖η‖ := norm_pos_iff.mpr hη
            have hcb : c₁ η * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖ ≤
                Real.exp 1 * (Ch + 1) * Real.exp (-(‖η‖ ^ 2 / (2 * δ) ^ 2)) := by
              by_cases hball : ‖η‖ ≤ 2 * δ
              · have hexp_ge : Real.exp (-1) ≤ Real.exp (-(‖η‖ ^ 2 / (2 * δ) ^ 2)) := by
                  apply Real.exp_le_exp.mpr
                  have hle1 : ‖η‖ ^ 2 / (2 * δ) ^ 2 ≤ 1 := by
                    rw [div_le_one (by positivity)]; exact pow_le_pow_left₀ (norm_nonneg _) hball 2
                  linarith only [hle1]
                have hexp1 : 1 ≤ Real.exp 1 * Real.exp (-(‖η‖ ^ 2 / (2 * δ) ^ 2)) := by
                  have hmul := mul_le_mul_of_nonneg_left hexp_ge (Real.exp_pos 1).le
                  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul; exact hmul
                have hCh_η : ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖ ≤ Ch + 1 := by
                  rw [hFh_eq]; have h : ‖(FourierTransform.fourier hξ : SchwartzMap R3 ℂ) η‖ ≤ Ch := by
                    have h' := hCh η; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h'; exact h'
                  linarith only [h]
                have hc1 : c₁ η ≤ 1 := c₁.le_one
                have hprod1 : c₁ η * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖ ≤ Ch + 1 := by
                  calc c₁ η * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖ ≤ 1 * (Ch + 1) :=
                        mul_le_mul hc1 hCh_η (norm_nonneg _) zero_le_one
                    _ = Ch + 1 := one_mul _
                have hprod2 := mul_le_mul_of_nonneg_left hexp1 (by positivity : 0 ≤ Ch + 1)
                linarith only [hprod1, hprod2]
              · push Not at hball
                rw [c₁.zero_of_le_dist (by simpa [c₁, dist_zero_right] using hball.le), zero_mul]
                positivity
            set A := Real.exp 1 * (Ch + 1) * Real.exp (-(‖η‖ ^ 2 / (2 * δ) ^ 2)) / ‖η‖
            set B := ‖η‖ * ‖FourierTransform.fourier (w n : R3 → ℂ) η‖
            have hAB : c₁ η * (‖FourierTransform.fourier (w n : R3 → ℂ) η‖ * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖) ≤ A * B := by
              have h1 : A * B = Real.exp 1 * (Ch + 1) * Real.exp (-(‖η‖ ^ 2 / (2 * δ) ^ 2)) * ‖FourierTransform.fourier (w n : R3 → ℂ) η‖ := by
                dsimp only [A, B]; field_simp [hn_pos.ne']
              rw [h1]
              exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hcb (norm_nonneg (FourierTransform.fourier (w n : R3 → ℂ) η)))
            have hq : 0 ≤ (A / Real.sqrt t - Real.sqrt t * B) ^ 2 := sq_nonneg _
            have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
            have htsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
            have hid : (A / Real.sqrt t - Real.sqrt t * B) ^ 2 = 2 * ((1 / (2 * t)) * A ^ 2) - 2 * (A * B) + 2 * ((t / 2) * B ^ 2) := by
              field_simp [hst, ht.ne']; rw [htsq]; ring
            have hA2 : A ^ 2 = (Real.exp 1 * (Ch + 1)) ^ 2 * (Real.exp (-(2 * ‖η‖ ^ 2 / (2 * δ) ^ 2)) * (‖η‖ ^ 2)⁻¹) := by
              dsimp only [A]
              have hexp2 : Real.exp (-(‖η‖ ^ 2 / (2 * δ) ^ 2)) ^ 2 = Real.exp (-(2 * ‖η‖ ^ 2 / (2 * δ) ^ 2)) := by
                rw [sq, ← Real.exp_add]; congr 1; ring
              rw [div_pow, mul_pow, hexp2, div_eq_mul_inv]; ring
            have hB2 : B ^ 2 = ‖η‖ ^ 2 * ‖FourierTransform.fourier (w n : R3 → ℂ) η‖ ^ 2 := by dsimp only [B]; ring
            rw [hA2, hB2] at hid; linarith only [hAB, hq, hid]
          have hint_r : Integrable (fun η : R3 =>
              (1 / (2 * t)) * ((Real.exp 1 * (Ch + 1)) ^ 2 * (Real.exp (-(2 * ‖η‖ ^ 2 / (2 * δ) ^ 2)) * (‖η‖ ^ 2)⁻¹)) +
              (t / 2) * (‖η‖ ^ 2 * ‖FourierTransform.fourier (w n : R3 → ℂ) η‖ ^ 2)) volume :=
            ((hG_int.const_mul _).const_mul _).add ((freq_kin_integrable (w n)).const_mul _)
          have hmono := integral_mono_ae hint_a hint_r hpt_ae
          rw [integral_add ((hG_int.const_mul _).const_mul _) ((freq_kin_integrable (w n)).const_mul _),
            integral_const_mul, integral_const_mul, integral_const_mul] at hmono
          have h1 : (Real.exp 1 * (Ch + 1)) ^ 2 * ∫ η : R3, Real.exp (-(2 * ‖η‖ ^ 2 / (2 * δ) ^ 2)) * (‖η‖ ^ 2)⁻¹ ≤
              (Real.exp 1 * (Ch + 1)) ^ 2 * (344 * δ) := by
            have := mul_le_mul_of_nonneg_left hG_le (sq_nonneg (Real.exp 1 * (Ch + 1)))
            linarith only [this]
          have h2 : h1NormSq (w n) ≤ E_b := le_trans (plancherel_kinetic_le_energy_lp (w n)) (hwE n)
          have h1' := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / (2 * t))
          have h2' := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ t / 2)
          unfold h1NormSq at h2'
          linarith only [hmono, h1', h2']
        have hcs := sq_le_of_amgm_kh2 (integral_nonneg fun η => mul_nonneg (c₁.nonneg' η) (by positivity))
          (by positivity : 0 ≤ (Real.exp 1 * (Ch + 1)) ^ 2 * (344 * δ)) hEb.le ham
        refine hcs.trans ?_
        have hsimp : Real.sqrt ((Real.exp 1 * (Ch + 1)) ^ 2 * (344 * δ)) * Real.sqrt E_b =
            A_low * Real.sqrt δ := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 344)]
          dsimp only [A_low]
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 344)]; ring
        rw [hsimp]
        dsimp only [δ]
        rw [Real.sqrt_sq (by positivity)]
        field_simp [hA_pos.ne']
        linarith
      · -- High-frequency piece ≤ δ₀ / 4 via L⁻¹ * (1/2)(E_b + Lh2)
        have hint_rhs : Integrable (fun η : R3 =>
            (1 / (2 * L)) * (‖η‖ ^ 2 * ‖FourierTransform.fourier (w n : R3 → ℂ) η‖ ^ 2 +
              ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖ ^ 2)) volume :=
          ((freq_kin_integrable (w n)).add hFh_sq_int).const_mul _
        have hmono := integral_mono hint_b hint_rhs fun η => by
          by_cases hLη : L ≤ ‖η‖
          · have hc2 : 1 - c₂ η ≤ 1 := by linarith [c₂.nonneg' η]
            have h1 : (1 - c₂ η) * (‖FourierTransform.fourier (w n : R3 → ℂ) η‖ * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖) ≤
                ‖FourierTransform.fourier (w n : R3 → ℂ) η‖ * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖ := by
              calc _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hc2 (by positivity)
                _ = _ := one_mul _
            have h2 : 1 ≤ ‖η‖ / L := (one_le_div hL_pos).mpr hLη
            have h3 : ‖FourierTransform.fourier (w n : R3 → ℂ) η‖ * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖ ≤
                (1 / L) * ((‖η‖ * ‖FourierTransform.fourier (w n : R3 → ℂ) η‖) * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖) := by
              have hm := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ ‖FourierTransform.fourier (w n : R3 → ℂ) η‖ * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖)
              linarith only [hm, show ‖η‖ / L * (‖FourierTransform.fourier (w n : R3 → ℂ) η‖ * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖) =
                (1 / L) * ((‖η‖ * ‖FourierTransform.fourier (w n : R3 → ℂ) η‖) * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖) by ring]
            have hab : (‖η‖ * ‖FourierTransform.fourier (w n : R3 → ℂ) η‖) * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖ ≤
                (1 / 2 : ℝ) * (‖η‖ ^ 2 * ‖FourierTransform.fourier (w n : R3 → ℂ) η‖ ^ 2 + ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖ ^ 2) := by
              nlinarith [sq_nonneg (‖η‖ * ‖FourierTransform.fourier (w n : R3 → ℂ) η‖ - ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖)]
            have hm2 := mul_le_mul_of_nonneg_left hab (by positivity : 0 ≤ 1 / L)
            have heq : (1 / L) * ((1 / 2 : ℝ) * (‖η‖ ^ 2 * ‖FourierTransform.fourier (w n : R3 → ℂ) η‖ ^ 2 + ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖ ^ 2)) =
                (1 / (2 * L)) * (‖η‖ ^ 2 * ‖FourierTransform.fourier (w n : R3 → ℂ) η‖ ^ 2 + ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖ ^ 2) := by ring
            linarith only [h1, h3, hm2, heq]
          · push Not at hLη
            have hc2 : c₂ η = 1 := c₂.one_of_mem_closedBall (by simp [c₂, Metric.mem_closedBall, dist_zero_right, hLη.le])
            rw [hc2, sub_self, zero_mul]; positivity
        rw [integral_const_mul, integral_add (freq_kin_integrable (w n)) hFh_sq_int] at hmono
        have hw_le : ∫ η : R3, ‖η‖ ^ 2 * ‖FourierTransform.fourier (w n : R3 → ℂ) η‖ ^ 2 ≤ E_b :=
          le_trans (plancherel_kinetic_le_energy_lp (w n)) (hwE n)
        have hsum_le : (1 / (2 * L)) * ((∫ η : R3, ‖η‖ ^ 2 * ‖FourierTransform.fourier (w n : R3 → ℂ) η‖ ^ 2) + Lh2) ≤
            (1 / (2 * L)) * (E_b + Lh2 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith only [hw_le]) (by positivity)
        have hL_ge : 2 * (E_b + Lh2 + 1) / δ₀ ≤ L := le_max_right _ _
        have hfinal : (1 / (2 * L)) * (E_b + Lh2 + 1) ≤ δ₀ / 4 := by
          rw [one_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          have hmul := (div_le_iff₀ hδ₀).mp hL_ge
          linarith only [hmul]
        exact hmono.trans (hsum_le.trans hfinal)
    refine ⟨N₀, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hFv_parseval n]
    have hFw_eq : ∀ η, FourierTransform.fourier (w n : R3 → ℂ) η = (FourierTransform.fourier (w n) : SchwartzMap R3 ℂ) η :=
      fun η => (congrFun (SchwartzMap.fourier_coe (w n)) η).symm
    have hint_all : Integrable (fun η : R3 => FourierTransform.fourier (w n : R3 → ℂ) η * star (FourierTransform.fourier (hξ : R3 → ℂ) η)) volume := by
      obtain ⟨Cw, hCw⟩ := (FourierTransform.fourier (w n)).decay' 0 0
      refine ((FourierTransform.fourier hξ).integrable.norm.const_mul Cw).mono'
        (by simp_rw [hFw_eq, hFh_eq]; exact ((FourierTransform.fourier (w n)).continuous.mul (Complex.continuous_conj.comp (FourierTransform.fourier hξ).continuous)).aestronglyMeasurable)
        (of_forall fun η => by
          rw [norm_mul, norm_star, hFw_eq, hFh_eq]
          have hb : ‖(FourierTransform.fourier (w n) : SchwartzMap R3 ℂ) η‖ ≤ Cw := by
            have h := hCw η; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h; exact h
          exact mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    have hint_m : Integrable (fun η : R3 => ((c₂ η * (1 - c₁ η) : ℝ) : ℂ) *
        (FourierTransform.fourier (w n : R3 → ℂ) η * star (FourierTransform.fourier (hξ : R3 → ℂ) η))) volume := by
      refine hint_all.norm.mono' ?_ (of_forall fun η => ?_)
      · simp_rw [hFw_eq, hFh_eq]
        exact ((Complex.ofRealCLM.continuous.comp (c₂.continuous.mul (continuous_const.sub c₁.continuous))).mul
          ((FourierTransform.fourier (w n)).continuous.mul (Complex.continuous_conj.comp (FourierTransform.fourier hξ).continuous))).aestronglyMeasurable
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h01 : 0 ≤ c₂ η * (1 - c₁ η) ∧ c₂ η * (1 - c₁ η) ≤ 1 := by
          constructor <;> nlinarith [c₁.nonneg' η, c₁.le_one (x := η), c₂.nonneg' η, c₂.le_one (x := η)]
        rw [abs_of_nonneg h01.1]
        calc (c₂ η * (1 - c₁ η)) * ‖FourierTransform.fourier (w n : R3 → ℂ) η * star (FourierTransform.fourier (hξ : R3 → ℂ) η)‖
            ≤ 1 * _ := mul_le_mul_of_nonneg_right h01.2 (norm_nonneg _)
          _ = _ := one_mul _
    have hint_r := hint_all.sub hint_m
    have hsplit : (fun η : R3 => FourierTransform.fourier (w n : R3 → ℂ) η * star (FourierTransform.fourier (hξ : R3 → ℂ) η)) =
        fun η => ((c₂ η * (1 - c₁ η) : ℝ) : ℂ) * (FourierTransform.fourier (w n : R3 → ℂ) η * star (FourierTransform.fourier (hξ : R3 → ℂ) η)) +
          ((1 - c₂ η * (1 - c₁ η) : ℝ) : ℂ) * (FourierTransform.fourier (w n : R3 → ℂ) η * star (FourierTransform.fourier (hξ : R3 → ℂ) η)) := by
      ext η; rw [Complex.ofReal_sub, Complex.ofReal_one]; ring
    have hint_r' : Integrable (fun η : R3 => ((1 - c₂ η * (1 - c₁ η) : ℝ) : ℂ) *
        (FourierTransform.fourier (w n : R3 → ℂ) η * star (FourierTransform.fourier (hξ : R3 → ℂ) η))) volume := by
      refine hint_r.congr (of_forall fun η => ?_)
      dsimp only [Pi.sub_apply]; rw [Complex.ofReal_sub, Complex.ofReal_one]; ring
    rw [hsplit, integral_add hint_m hint_r']
    have h1 := norm_add_le
      (∫ η : R3, ((c₂ η * (1 - c₁ η) : ℝ) : ℂ) * (FourierTransform.fourier (w n : R3 → ℂ) η * star (FourierTransform.fourier (hξ : R3 → ℂ) η)))
      (∫ η : R3, ((1 - c₂ η * (1 - c₁ η) : ℝ) : ℂ) * (FourierTransform.fourier (w n : R3 → ℂ) η * star (FourierTransform.fourier (hξ : R3 → ℂ) η)))
    have h2 := hN₀ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h2
    have h3 := hrem_le n
    linarith only [h1, h2, h3, hδ₀]
  -- Step 5: Combine Plancherel + high-frequency cutoff K + DCT on closedBall 0 K!
  rw [Metric.tendsto_atTop]
  intro ε hε
  set K : ℝ := Real.sqrt (2 * (C₁ + 1) / ε) + 1
  have hK_pos : 0 < K := by positivity
  have hK_tail : C₁ / K ^ 2 < ε / 2 := by
    have h1 : 2 * (C₁ + 1) / ε < K ^ 2 := by
      have hs : Real.sqrt (2 * (C₁ + 1) / ε) < K := by dsimp only [K]; linarith
      have hsq := pow_lt_pow_left₀ hs (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (by positivity)] at hsq
    rw [div_lt_iff₀ (sq_pos_of_pos hK_pos)]
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith only [h2]
  -- DCT on closedBall 0 K for ∫_{closedBall 0 K} ‖fourier (v n) ξ‖^2 → 0
  have hball_lim : Tendsto (fun n => ∫ ξ in Metric.closedBall (0 : R3) K, ‖FourierTransform.fourier (v n : R3 → ℂ) ξ‖ ^ 2) atTop (𝓝 0) := by
    have hdom : IntegrableOn (fun _ : R3 => C₂ ^ 2) (Metric.closedBall (0 : R3) K) volume :=
      integrableOn_const (C := C₂ ^ 2) (hs := (measure_closedBall_lt_top (x := (0 : R3)) (r := K)).ne)
    have h0 : ∫ _ξ in Metric.closedBall (0 : R3) K, (0 : ℝ) = 0 := by simp
    rw [← h0]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => C₂ ^ 2) ?_ hdom ?_ ?_
    · intro n
      have hF : ∀ ξ, FourierTransform.fourier (v n : R3 → ℂ) ξ = (FourierTransform.fourier (v n) : SchwartzMap R3 ℂ) ξ :=
        fun ξ => (congrFun (SchwartzMap.fourier_coe (v n)) ξ).symm
      simp_rw [hF]; exact (FourierTransform.fourier (v n)).continuous.norm.pow 2 |>.aestronglyMeasurable
    · intro n; refine of_forall fun ξ => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hFv_bdd n ξ) 2
    · refine of_forall fun ξ => ?_
      simpa only [zero_pow two_ne_zero] using (hFv_pt ξ).pow 2
  rw [Metric.tendsto_atTop] at hball_lim
  obtain ⟨N₀, hN₀⟩ := hball_lim (ε / 2) (by positivity)
  refine ⟨N₀, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  have hle_v : ∫ z in Metric.closedBall (0 : R3) R, ‖(w n : R3 → ℂ) z‖ ^ 2 ≤ ∫ z : R3, ‖(v n : R3 → ℂ) z‖ ^ 2 := by
    have hv_sq_int : Integrable (fun z : R3 => ‖(v n : R3 → ℂ) z‖ ^ 2) volume :=
      ((v n).memLp 2 volume).norm.integrable_sq
    have hw_sq_int : Integrable (fun z : R3 => ‖(w n : R3 → ℂ) z‖ ^ 2) volume :=
      ((w n).memLp 2 volume).norm.integrable_sq
    have heq_on : ∫ z in Metric.closedBall (0 : R3) R, ‖(w n : R3 → ℂ) z‖ ^ 2 =
        ∫ z in Metric.closedBall (0 : R3) R, ‖(v n : R3 → ℂ) z‖ ^ 2 := by
      refine setIntegral_congr_fun measurableSet_closedBall fun z hz => ?_
      rw [hv_apply n z, b.one_of_mem_closedBall hz, Complex.ofReal_one, one_mul]
    rw [heq_on]
    exact setIntegral_le_integral hv_sq_int (of_forall fun _ => sq_nonneg _)
  have hplanch : ∫ z : R3, ‖(v n : R3 → ℂ) z‖ ^ 2 = ∫ ξ : R3, ‖FourierTransform.fourier (v n : R3 → ℂ) ξ‖ ^ 2 := by
    have hsq : ∀ φ : SchwartzMap R3 ℂ, ∫ x : R3, ‖(φ : R3 → ℂ) x‖ ^ 2 = ‖φ.toLp 2 volume‖ ^ 2 := fun φ => by
      have hmem := φ.memLp 2 volume
      have hnorm : ‖φ.toLp 2 volume‖ = (eLpNorm (φ : R3 → ℂ) 2 volume).toReal := by
        have hcoe : (φ.toLp 2 volume : R3 → ℂ) =ᵐ[volume] (φ : R3 → ℂ) := hmem.coeFn_toLp
        rw [Lp.norm_def, eLpNorm_congr_ae hcoe]
      rw [hnorm, eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_ofNat, one_div]
      rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
      norm_num
      have hint : Integrable (fun x : R3 => ‖(φ : R3 → ℂ) x‖ ^ 2) volume := by
        simpa [Real.rpow_two] using hmem.integrable_norm_rpow (by norm_num) (by norm_num)
      rw [integral_eq_lintegral_of_nonneg_ae (of_forall fun _ => sq_nonneg _) hint.aestronglyMeasurable]
      congr 1; refine lintegral_congr fun x => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
    have hF : (fun ξ : R3 => ‖FourierTransform.fourier (v n : R3 → ℂ) ξ‖ ^ 2) =
        fun ξ => ‖((FourierTransform.fourier (v n) : SchwartzMap R3 ℂ) : R3 → ℂ) ξ‖ ^ 2 := by
      ext ξ; exact congrArg (fun z => ‖z‖ ^ 2) (congrFun (SchwartzMap.fourier_coe (v n)) ξ).symm
    rw [hF, hsq (FourierTransform.fourier (v n)), hsq (v n), ← SchwartzMap.toLp_fourier_eq (v n)]
    change ‖(v n).toLp 2 volume‖ ^ 2 = ‖Lp.fourierTransformₗᵢ R3 ℂ ((v n).toLp 2 volume)‖ ^ 2
    rw [(Lp.fourierTransformₗᵢ R3 ℂ).norm_map]
  have hFv_sq_int : Integrable (fun ξ : R3 => ‖FourierTransform.fourier (v n : R3 → ℂ) ξ‖ ^ 2) volume := by
    have hF : (fun ξ : R3 => ‖FourierTransform.fourier (v n : R3 → ℂ) ξ‖ ^ 2) =
        fun ξ => ‖((FourierTransform.fourier (v n) : SchwartzMap R3 ℂ) : R3 → ℂ) ξ‖ ^ 2 := by
      ext ξ; exact congrArg (fun z => ‖z‖ ^ 2) (congrFun (SchwartzMap.fourier_coe (v n)) ξ).symm
    rw [hF]; exact ((FourierTransform.fourier (v n)).memLp 2 volume).norm.integrable_sq
  have hsplit : ∫ ξ : R3, ‖FourierTransform.fourier (v n : R3 → ℂ) ξ‖ ^ 2 =
      (∫ ξ in Metric.closedBall (0 : R3) K, ‖FourierTransform.fourier (v n : R3 → ℂ) ξ‖ ^ 2) +
      (∫ ξ in (Metric.closedBall (0 : R3) K)ᶜ, ‖FourierTransform.fourier (v n : R3 → ℂ) ξ‖ ^ 2) :=
    (integral_add_compl measurableSet_closedBall hFv_sq_int).symm
  have hcompl_le : ∫ ξ in (Metric.closedBall (0 : R3) K)ᶜ, ‖FourierTransform.fourier (v n : R3 → ℂ) ξ‖ ^ 2 ≤ C₁ / K ^ 2 := by
    have h1 : ∫ ξ in (Metric.closedBall (0 : R3) K)ᶜ, ‖FourierTransform.fourier (v n : R3 → ℂ) ξ‖ ^ 2 ≤
        ∫ ξ in (Metric.closedBall (0 : R3) K)ᶜ, (1 / K ^ 2) * (‖ξ‖ ^ 2 * ‖FourierTransform.fourier (v n : R3 → ℂ) ξ‖ ^ 2) := by
      refine setIntegral_mono_on hFv_sq_int.integrableOn ((freq_kin_integrable (v n)).const_mul _).integrableOn
        measurableSet_closedBall.compl fun ξ hξ => ?_
      have hgt : K < ‖ξ‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hξ
      have hle : K ^ 2 ≤ ‖ξ‖ ^ 2 := pow_le_pow_left₀ hK_pos.le hgt.le 2
      have hdiv : 1 ≤ (1 / K ^ 2) * ‖ξ‖ ^ 2 := by
        rw [one_div, inv_mul_eq_div, one_le_div (sq_pos_of_pos hK_pos)]; exact hle
      have hmul := mul_le_mul_of_nonneg_right hdiv (sq_nonneg ‖FourierTransform.fourier (v n : R3 → ℂ) ξ‖)
      linarith only [hmul]
    rw [integral_const_mul] at h1
    have h2 : ∫ ξ in (Metric.closedBall (0 : R3) K)ᶜ, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (v n : R3 → ℂ) ξ‖ ^ 2 ≤ h1NormSq (v n) :=
      setIntegral_le_integral (freq_kin_integrable (v n)) (of_forall fun _ => by positivity)
    have h3 := hv_h1 n
    have h4 : (1 / K ^ 2) * h1NormSq (v n) ≤ C₁ / K ^ 2 := by
      rw [one_div, inv_mul_eq_div]; exact div_le_div_of_nonneg_right h3 (sq_nonneg K)
    have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / K ^ 2)
    linarith only [h1, h4, h5]
  have hball_lt := hN₀ n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hball_lt
  linarith only [hle_v, hplanch, hsplit, hball_lt, hcompl_le, hK_tail]

-- L^6 norm of a profile ψ = U(-τ)(S_{lam, x} φ)

lemma L6_profile_eq_scaled (φ ψ : SchwartzMap R3 ℂ) {lam : ℝ} (hlam : 0 < lam) (x : R3) (τ : ℝ)
    (hψ : ∀ y : R3, (ψ : R3 → ℂ) y =
      Ufree (-τ) (fun z => ((Real.sqrt lam : ℝ) : ℂ) * φ (lam • (z - x))) y) :
    ∫ y : R3, ‖(ψ : R3 → ℂ) y‖ ^ 6 = ∫ z : R3, ‖schrodFun (-(lam ^ 2 * τ)) (φ : R3 → ℂ) z‖ ^ 6 := by
  -- Show (ψ y) =ᵐ[volume] √lam * schrodFun (-(lam^2 * τ)) φ (lam • (y - x))
  have hae_sc : ∀ᵐ z : R3 ∂volume,
      schrodFun (-(lam ^ 2 * τ)) (φ : R3 → ℂ) z =
        Ufree (-(lam ^ 2 * τ)) (φ : R3 → ℂ) z := by
    rw [schrodFun_of_memLp _ (φ.memLp 2 volume)]
    let g : R3 → ℂ := fun ζ => schrodMult (-(lam ^ 2 * τ)) ζ * FourierTransform.fourier (φ : R3 → ℂ) ζ
    have hFφ : ∀ ζ, FourierTransform.fourier (φ : R3 → ℂ) ζ = (FourierTransform.fourier φ : SchwartzMap R3 ℂ) ζ :=
      fun ζ => (congrFun (SchwartzMap.fourier_coe φ) ζ).symm
    have hg1 : Integrable g volume := by
      refine (FourierTransform.fourier φ).integrable.norm.mono'
        (by dsimp only [g]; simp_rw [hFφ]; exact ((continuous_schrodMult _).mul (FourierTransform.fourier φ).continuous).aestronglyMeasurable)
        (of_forall fun ζ => by dsimp only [g]; rw [norm_mul, norm_schrodMult, one_mul, hFφ])
    have hg2 : MemLp g 2 volume := by
      refine ((FourierTransform.fourier φ).memLp 2 volume).norm.mono'
        (by dsimp only [g]; simp_rw [hFφ]; exact ((continuous_schrodMult _).mul (FourierTransform.fourier φ).continuous).aestronglyMeasurable)
        (of_forall fun ζ => by dsimp only [g]; rw [norm_mul, norm_schrodMult, one_mul, hFφ])
    have hlp : schrodL2 (-(lam ^ 2 * τ)) ((φ.memLp 2 volume).toLp (φ : R3 → ℂ)) = (Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) := by
      unfold schrodL2
      simp only [LinearIsometry.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry]
      refine congrArg (Lp.fourierTransformₗᵢ R3 ℂ).symm ?_
      apply Lp.ext
      filter_upwards [schrodMultL2_coeFn (-(lam ^ 2 * τ)) (Lp.fourierTransformₗᵢ R3 ℂ ((φ.memLp 2 volume).toLp (φ : R3 → ℂ))),
        fourierL2_eq_ae_fourier φ.integrable (φ.memLp 2 volume), hg2.coeFn_toLp] with ζ h1 h2 h3
      change ((schrodMultL2 (-(lam ^ 2 * τ))) ((Lp.fourierTransformₗᵢ R3 ℂ) ((φ.memLp 2 volume).toLp (φ : R3 → ℂ))) : R3 → ℂ) ζ = _
      rw [h1, h2, h3]
    rw [hlp]
    filter_upwards [fourierInvL2_eq_ae_fourierInv hg1 hg2] with z hz
    rw [hz]; rfl
  have hU_eq : ∀ y : R3, (ψ : R3 → ℂ) y = ((Real.sqrt lam : ℝ) : ℂ) * Ufree (-(lam ^ 2 * τ)) (φ : R3 → ℂ) (lam • (y - x)) := fun y => by
    rw [hψ y]
    obtain ⟨φ_sc, hφ_sc⟩ := schwartz_rescale_translate φ hlam x
    have hφ_eq : (fun z => ((Real.sqrt lam : ℝ) : ℂ) * φ (lam • (z - x))) = (φ_sc : R3 → ℂ) :=
      funext fun z => (hφ_sc z).symm
    rw [hφ_eq]; unfold Ufree; rw [Real.fourierInv_eq, Real.fourierInv_eq]
    have hpt : ∀ ξ : R3,
        Real.fourierChar (inner ℝ ξ y) • (Complex.exp ((-(4 * Real.pi ^ 2 * (-τ) * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
          FourierTransform.fourier (φ_sc : R3 → ℂ) ξ) =
        (((Real.sqrt lam * lam⁻¹ ^ 3 : ℝ) : ℂ)) *
          (Real.fourierChar (inner ℝ (lam⁻¹ • ξ) (lam • (y - x))) •
            (Complex.exp ((-(4 * Real.pi ^ 2 * (-(lam ^ 2 * τ)) * ‖lam⁻¹ • ξ‖ ^ 2) : ℝ) * Complex.I) *
              FourierTransform.fourier (φ : R3 → ℂ) (lam⁻¹ • ξ))) := fun ξ => by
      rw [fourier_rescale_translate φ φ_sc hlam x hφ_sc ξ]
      have hin : inner ℝ (lam⁻¹ • ξ) (lam • (y - x)) = inner ℝ ξ y - inner ℝ x ξ := by
        rw [inner_smul_left, inner_smul_right]; simp only [conj_trivial]
        rw [← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul, inner_sub_right, real_inner_comm ξ x]
      have hfc : (Real.fourierChar (inner ℝ ξ y) : ℂ) * (Real.fourierChar (-inner ℝ x ξ) : ℂ) =
          (Real.fourierChar (inner ℝ (lam⁻¹ • ξ) (lam • (y - x))) : ℂ) := by
        rw [hin, sub_eq_add_neg, AddChar.map_add_eq_mul, Circle.coe_mul]
      have hsm : (-(4 * Real.pi ^ 2 * (-τ) * ‖ξ‖ ^ 2) : ℝ) =
          -(4 * Real.pi ^ 2 * (-(lam ^ 2 * τ)) * ‖lam⁻¹ • ξ‖ ^ 2) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam), mul_pow]
        field_simp [hlam.ne']
      rw [hsm]
      simp only [Circle.smul_def, smul_eq_mul]
      rw [← hfc]; ring
    simp_rw [hpt, integral_const_mul]
    rw [Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure R3))
      (f := fun ζ : R3 => Real.fourierChar (inner ℝ ζ (lam • (y - x))) •
        (Complex.exp ((-(4 * Real.pi ^ 2 * (-(lam ^ 2 * τ)) * ‖ζ‖ ^ 2) : ℝ) * Complex.I) *
          FourierTransform.fourier (φ : R3 → ℂ) ζ))
      lam⁻¹ (hR := (inv_pos.mpr hlam).le), finrank_R3_lp, inv_pow, inv_inv, Complex.real_smul]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv]
    have hlc : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
    have hcoef_c : (↑(Real.sqrt lam) * ((↑lam : ℂ) ^ 3)⁻¹) * (↑lam ^ 3) = ↑(Real.sqrt lam) := by field_simp [hlc]
    rw [← mul_assoc, hcoef_c]
  have h1 : (fun y : R3 => ‖(ψ : R3 → ℂ) y‖ ^ 6) =
      fun y => lam ^ 3 * ‖Ufree (-(lam ^ 2 * τ)) (φ : R3 → ℂ) (lam • (y - x))‖ ^ 6 := by
    ext y; rw [hU_eq y, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hlam), mul_pow]
    have hsq : Real.sqrt lam ^ 6 = lam ^ 3 := by
      calc Real.sqrt lam ^ 6 = (Real.sqrt lam ^ 2) ^ 3 := by ring
        _ = lam ^ 3 := by rw [Real.sq_sqrt hlam.le]
    rw [hsq]
  rw [h1, integral_const_mul]
  have hshift := integral_sub_right_eq_self (μ := (volume : Measure R3))
    (fun y : R3 => ‖Ufree (-(lam ^ 2 * τ)) (φ : R3 → ℂ) (lam • y)‖ ^ 6) x
  rw [hshift, Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure R3))
    (f := fun z : R3 => ‖Ufree (-(lam ^ 2 * τ)) (φ : R3 → ℂ) z‖ ^ 6)
    lam (hR := hlam.le), finrank_R3_lp, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hlam.ne'), one_mul]
  refine integral_congr_ae ?_
  filter_upwards [hae_sc] with z hz
  rw [hz]

lemma L6_profile_dispersive_tendsto_zero (φ : SchwartzMap R3 ℂ) (ψ : ℕ → SchwartzMap R3 ℂ)
    (lam : ℕ → ℝ) (x : ℕ → R3) (τ : ℕ → ℝ)
    (hψ : ∀ n, 0 < lam n ∧ ∀ y, (ψ n : R3 → ℂ) y =
      Ufree (-(τ n)) (fun z => ((Real.sqrt (lam n) : ℝ) : ℂ) * φ (lam n • (z - x n))) y)
    (hdiv : (∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀, M ≤ lam n ^ 2 * τ n) ∨
      (∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀, lam n ^ 2 * τ n ≤ -M)) :
    Tendsto (fun n => ∫ y : R3, ‖(ψ n : R3 → ℂ) y‖ ^ 6) atTop (𝓝 0) := by
  -- Clean abs_inf proof
  have habs_inf' : ∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀, M ≤ |lam n ^ 2 * τ n| := fun M => by
    rcases hdiv with hp | hn
    · obtain ⟨N₀, hN₀⟩ := hp M
      exact ⟨N₀, fun n hn => le_trans (hN₀ n hn) (le_abs_self _)⟩
    · obtain ⟨N₀, hN₀⟩ := hn M
      exact ⟨N₀, fun n hn => le_trans (by linarith [hN₀ n hn]) (neg_le_abs _)⟩
  set L1φ : ℝ := ∫ y : R3, ‖(φ : R3 → ℂ) y‖
  set L2φ : ℝ := ∫ y : R3, ‖(φ : R3 → ℂ) y‖ ^ 2
  have hL1_nn : 0 ≤ L1φ := integral_nonneg fun _ => norm_nonneg _
  have hL2_nn : 0 ≤ L2φ := integral_nonneg fun _ => sq_nonneg _
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M₀ : ℝ := max 1 (((L1φ ^ 4 * L2φ + 1) / ε) ^ (1 / 6 : ℝ) / (4 * Real.pi) + 1)
  obtain ⟨N₀, hN₀⟩ := habs_inf' M₀
  refine ⟨N₀, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => by positivity),
    L6_profile_eq_scaled φ (ψ n) (hψ n).1 (x n) (τ n) (hψ n).2]
  have hs_pos : 0 < |lam n ^ 2 * τ n| := lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_max_left _ _)) (hN₀ n hn)
  have hs_ne : -(lam n ^ 2 * τ n) ≠ 0 := neg_ne_zero.mpr (abs_pos.mp hs_pos)
  have hdisp := schrodFun_dispersive_L1_Linf (t := -(lam n ^ 2 * τ n)) hs_ne φ.integrable (φ.memLp 2 volume)
  rw [abs_neg] at hdisp
  set B : ℝ := (4 * Real.pi * |lam n ^ 2 * τ n|) ^ (-(3 / 2 : ℝ)) * L1φ
  have hB_nn : 0 ≤ B := by positivity
  have h2_int : Integrable (fun z : R3 => ‖schrodFun (-(lam n ^ 2 * τ n)) (φ : R3 → ℂ) z‖ ^ 2) volume := by
    rw [schrodFun_of_memLp _ (φ.memLp 2 volume)]
    exact (Lp.memLp _).norm.integrable_sq
  have h2_val : ∫ z : R3, ‖schrodFun (-(lam n ^ 2 * τ n)) (φ : R3 → ℂ) z‖ ^ 2 = L2φ := by
    have hl := schrodFun_L2_isometry (-(lam n ^ 2 * τ n)) (φ.memLp 2 volume)
    rw [integral_eq_lintegral_of_nonneg_ae (of_forall fun _ => sq_nonneg _) h2_int.aestronglyMeasurable,
      hl, ← integral_eq_lintegral_of_nonneg_ae (of_forall fun _ => sq_nonneg _) ((φ.memLp 2 volume).norm.integrable_sq).aestronglyMeasurable]
  have h6_int : Integrable (fun z : R3 => ‖schrodFun (-(lam n ^ 2 * τ n)) (φ : R3 → ℂ) z‖ ^ 6) volume := by
    refine (h2_int.const_mul (B ^ 4)).mono' ((aestronglyMeasurable_schrodFun _ _).norm.pow 6) ?_
    filter_upwards [hdisp] with z hz
    rw [Real.norm_of_nonneg (by positivity)]
    have h4 : ‖schrodFun (-(lam n ^ 2 * τ n)) (φ : R3 → ℂ) z‖ ^ 4 ≤ B ^ 4 :=
      pow_le_pow_left₀ (norm_nonneg _) hz 4
    have hmul := mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖schrodFun (-(lam n ^ 2 * τ n)) (φ : R3 → ℂ) z‖)
    linarith only [hmul, show ‖schrodFun (-(lam n ^ 2 * τ n)) (φ : R3 → ℂ) z‖ ^ 6 =
      ‖schrodFun (-(lam n ^ 2 * τ n)) (φ : R3 → ℂ) z‖ ^ 4 * ‖schrodFun (-(lam n ^ 2 * τ n)) (φ : R3 → ℂ) z‖ ^ 2 by ring]
  have hmono := integral_mono_ae h6_int (h2_int.const_mul (B ^ 4)) (by
    filter_upwards [hdisp] with z hz
    have h4 : ‖schrodFun (-(lam n ^ 2 * τ n)) (φ : R3 → ℂ) z‖ ^ 4 ≤ B ^ 4 :=
      pow_le_pow_left₀ (norm_nonneg _) hz 4
    have hmul := mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖schrodFun (-(lam n ^ 2 * τ n)) (φ : R3 → ℂ) z‖)
    linarith only [hmul, show ‖schrodFun (-(lam n ^ 2 * τ n)) (φ : R3 → ℂ) z‖ ^ 6 =
      ‖schrodFun (-(lam n ^ 2 * τ n)) (φ : R3 → ℂ) z‖ ^ 4 * ‖schrodFun (-(lam n ^ 2 * τ n)) (φ : R3 → ℂ) z‖ ^ 2 by ring])
  rw [integral_const_mul, h2_val] at hmono
  refine lt_of_le_of_lt hmono ?_
  have hB4 : B ^ 4 = (4 * Real.pi * |lam n ^ 2 * τ n|) ^ (-(6 : ℝ)) * L1φ ^ 4 := by
    dsimp only [B]; rw [mul_pow, ← Real.rpow_natCast ((4 * Real.pi * |lam n ^ 2 * τ n|) ^ (-(3 / 2 : ℝ))), ← Real.rpow_mul (by positivity)]; norm_num
  rw [hB4, mul_assoc]
  have hgt : ((L1φ ^ 4 * L2φ + 1) / ε) ^ (1 / 6 : ℝ) < 4 * Real.pi * |lam n ^ 2 * τ n| := by
    have h1 : ((L1φ ^ 4 * L2φ + 1) / ε) ^ (1 / 6 : ℝ) / (4 * Real.pi) + 1 ≤ M₀ := le_max_right _ _
    have h2 : ((L1φ ^ 4 * L2φ + 1) / ε) ^ (1 / 6 : ℝ) / (4 * Real.pi) < |lam n ^ 2 * τ n| := by linarith only [h1, hN₀ n hn]
    have h3 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * Real.pi)).mp h2
    linarith only [h3]
  have hpow : (4 * Real.pi * |lam n ^ 2 * τ n|) ^ (-(6 : ℝ)) < ε / (L1φ ^ 4 * L2φ + 1) := by
    have hA : 0 < (L1φ ^ 4 * L2φ + 1) / ε := by positivity
    have h1 : (((L1φ ^ 4 * L2φ + 1) / ε) ^ (1 / 6 : ℝ)) ^ (6 : ℝ) < (4 * Real.pi * |lam n ^ 2 * τ n|) ^ (6 : ℝ) :=
      Real.rpow_lt_rpow (by positivity) hgt (by norm_num)
    rw [← Real.rpow_mul hA.le] at h1; norm_num at h1
    rw [Real.rpow_neg (by positivity)]
    have h2 := inv_strictAnti₀ hA h1
    rw [inv_div] at h2
    rw [abs_mul, abs_of_pos (sq_pos_of_pos (hψ n).1)]
    have h6 : (4 * Real.pi * (lam n ^ 2 * |τ n|)) ^ (6 : ℝ) = (4 * Real.pi * (lam n ^ 2 * |τ n|)) ^ (6 : ℕ) := by norm_cast
    rw [h6]; exact h2
  have hle1 : (4 * Real.pi * |lam n ^ 2 * τ n|) ^ (-(6 : ℝ)) * (L1φ ^ 4 * L2φ) ≤
      (4 * Real.pi * |lam n ^ 2 * τ n|) ^ (-(6 : ℝ)) * (L1φ ^ 4 * L2φ + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (by positivity) _)
  have hlt2 : (4 * Real.pi * |lam n ^ 2 * τ n|) ^ (-(6 : ℝ)) * (L1φ ^ 4 * L2φ + 1) < ε := by
    have h := mul_lt_mul_of_pos_right hpow (by positivity : 0 < L1φ ^ 4 * L2φ + 1)
    have hpos_d : (L1φ ^ 4 * L2φ + 1 : ℝ) ≠ 0 := by positivity
    rw [div_mul_cancel₀ _ hpos_d] at h; exact h
  exact lt_of_le_of_lt hle1 hlt2

-- Scaling invariance of energy and W0Int when pulling back B n into the (lam n, x n, 0) frame

lemma pull_back_schwartz (B : SchwartzMap R3 ℂ) {lam : ℝ} (hlam : 0 < lam) (x : R3) :
    ∃ Btilde : SchwartzMap R3 ℂ,
      (∀ z : R3, (Btilde : R3 → ℂ) z = ((Real.sqrt lam⁻¹ : ℝ) : ℂ) * B (x + lam⁻¹ • z)) ∧
      NLSCritical.energy (Btilde : R3 → ℂ) = NLSCritical.energy (B : R3 → ℂ) ∧
      (∀ χ : SchwartzMap R3 ℂ, h1Inner Btilde χ = W0Int B lam x 0 χ) := by
  obtain ⟨Bt, hBt⟩ := schwartz_rescale_translate B (inv_pos.mpr hlam) (-(lam • x))
  have hBt_apply : ∀ z : R3, (Bt : R3 → ℂ) z = ((Real.sqrt lam⁻¹ : ℝ) : ℂ) * B (x + lam⁻¹ • z) := fun z => by
    rw [hBt z]; congr 2
    rw [sub_neg_eq_add, smul_add, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul, add_comm]
  have hFBt : ∀ η : R3, FourierTransform.fourier (Bt : R3 → ℂ) η =
      ((Real.sqrt lam⁻¹ * lam ^ 3 : ℝ) : ℂ) *
        (Real.fourierChar (inner ℝ x (lam • η)) • FourierTransform.fourier (B : R3 → ℂ) (lam • η)) := fun η => by
    rw [fourier_rescale_translate B Bt (inv_pos.mpr hlam) (-(lam • x)) hBt η, inv_inv]
    congr 2
    rw [inner_neg_left, neg_neg, inner_smul_left, inner_smul_right]; simp only [conj_trivial]
  have h1_eq : h1NormSq Bt = h1NormSq B := by
    unfold h1NormSq
    have hpt : (fun η : R3 => ‖η‖ ^ 2 * ‖FourierTransform.fourier (Bt : R3 → ℂ) η‖ ^ 2) =
        fun η => lam ^ 3 * (‖lam • η‖ ^ 2 * ‖FourierTransform.fourier (B : R3 → ℂ) (lam • η)‖ ^ 2) := by
      ext η; rw [hFBt η, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
        Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul,
        norm_smul, Real.norm_eq_abs, abs_of_pos hlam, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (inv_pos.mpr hlam).le]
      field_simp [hlam.ne']
    rw [hpt, integral_const_mul,
      Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure R3))
        (f := fun ξ : R3 => ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (B : R3 → ℂ) ξ‖ ^ 2)
        lam (hR := hlam.le), finrank_R3_lp, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 3 hlam.ne'), one_mul]
  have h6_eq : ∫ z : R3, ‖(Bt : R3 → ℂ) z‖ ^ 6 = ∫ y : R3, ‖(B : R3 → ℂ) y‖ ^ 6 := by
    have hpt : (fun z : R3 => ‖(Bt : R3 → ℂ) z‖ ^ 6) =
        fun z => lam⁻¹ ^ 3 * ‖(B : R3 → ℂ) (x + lam⁻¹ • z)‖ ^ 6 := by
      ext z; rw [hBt_apply z, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.sqrt_pos.mpr (inv_pos.mpr hlam)), mul_pow]
      have hsq : Real.sqrt lam⁻¹ ^ 6 = lam⁻¹ ^ 3 := by
        calc Real.sqrt lam⁻¹ ^ 6 = (Real.sqrt lam⁻¹ ^ 2) ^ 3 := by ring
          _ = lam⁻¹ ^ 3 := by rw [Real.sq_sqrt (inv_pos.mpr hlam).le]
      rw [hsq]
    rw [hpt, integral_const_mul]
    have h1 : (fun z : R3 => ‖(B : R3 → ℂ) (x + lam⁻¹ • z)‖ ^ 6) =
        fun z => ‖(B : R3 → ℂ) (lam⁻¹ • (z + lam • x))‖ ^ 6 := by
      ext z; congr 2; rw [smul_add, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul, add_comm]
    rw [h1, integral_add_right_eq_self (μ := (volume : Measure R3)) (fun z : R3 => ‖(B : R3 → ℂ) (lam⁻¹ • z)‖ ^ 6) (lam • x),
      Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure R3))
        (f := fun y : R3 => ‖(B : R3 → ℂ) y‖ ^ 6) lam⁻¹ (hR := (inv_pos.mpr hlam).le),
      finrank_R3_lp, smul_eq_mul, inv_pow, inv_inv, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 3 hlam.ne'), one_mul]
  have hE_eq : NLSCritical.energy (Bt : R3 → ℂ) = NLSCritical.energy (B : R3 → ℂ) := by
    rw [energy_eq_h1_plus_L6 Bt, energy_eq_h1_plus_L6 B, h1_eq, h6_eq]
  refine ⟨Bt, hBt_apply, hE_eq, fun χ => ?_⟩
  obtain ⟨χ_sc, hχ_sc⟩ := schwartz_rescale_translate χ hlam x
  have hχ_eq : (fun z => ((Real.sqrt lam : ℝ) : ℂ) * χ (lam • (z - x))) = (χ_sc : R3 → ℂ) :=
    funext fun z => (hχ_sc z).symm
  unfold h1Inner W0Int
  rw [hχ_eq]
  simp only [mul_zero, zero_mul, neg_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul]
  have hpt : (fun η : R3 => ‖η‖ ^ 2 * (FourierTransform.fourier (Bt : R3 → ℂ) η *
      star (FourierTransform.fourier (χ : R3 → ℂ) η)).re) =
      fun η => lam ^ 3 * (‖lam • η‖ ^ 2 * (FourierTransform.fourier (B : R3 → ℂ) (lam • η) *
        star (FourierTransform.fourier (χ_sc : R3 → ℂ) (lam • η))).re) := by
    ext η
    rw [hFBt η, fourier_rescale_translate χ χ_sc hlam x hχ_sc (lam • η)]
    have hinv_sm : lam⁻¹ • (lam • η) = η := by rw [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
    rw [hinv_sm]
    have hfc_star : star (Real.fourierChar (-inner ℝ x (lam • η)) : ℂ) = (Real.fourierChar (inner ℝ x (lam • η)) : ℂ) := by
      rw [Real.fourierChar_apply, Real.fourierChar_apply, Complex.star_def, ← Complex.exp_conj]
      congr 1; simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
    have hnorm : ‖lam • η‖ ^ 2 = lam ^ 2 * ‖η‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam, mul_pow]
    have hcoef : Real.sqrt lam⁻¹ * lam ^ 3 = lam ^ 3 * lam ^ 2 * (Real.sqrt lam * lam⁻¹ ^ 3) := by
      rw [Real.sqrt_inv]
      have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
      have hsr : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
      field_simp [hlam.ne', hsr]; exact hsq.symm
    rw [hnorm]
    have hcm1 : ((Real.sqrt lam⁻¹ * lam ^ 3 : ℝ) : ℂ) *
        (Real.fourierChar (inner ℝ x (lam • η)) • FourierTransform.fourier (B : R3 → ℂ) (lam • η)) *
        star (FourierTransform.fourier (χ : R3 → ℂ) η) =
        ((Real.sqrt lam⁻¹ * lam ^ 3 : ℝ) : ℂ) *
        ((Real.fourierChar (inner ℝ x (lam • η)) : ℂ) * FourierTransform.fourier (B : R3 → ℂ) (lam • η) *
          star (FourierTransform.fourier (χ : R3 → ℂ) η)) := by
      simp only [Circle.smul_def, smul_eq_mul]; ring
    have hcm2 : FourierTransform.fourier (B : R3 → ℂ) (lam • η) *
        star (((Real.sqrt lam * lam⁻¹ ^ 3 : ℝ) : ℂ) *
          (Real.fourierChar (-inner ℝ x (lam • η)) • FourierTransform.fourier (χ : R3 → ℂ) η)) =
        ((Real.sqrt lam * lam⁻¹ ^ 3 : ℝ) : ℂ) *
        ((Real.fourierChar (inner ℝ x (lam • η)) : ℂ) * FourierTransform.fourier (B : R3 → ℂ) (lam • η) *
          star (FourierTransform.fourier (χ : R3 → ℂ) η)) := by
      simp only [Circle.smul_def, smul_eq_mul, star_mul, Complex.star_def, Complex.conj_ofReal]
      have hfc' : (starRingEnd ℂ) (Real.fourierChar (-inner ℝ x (lam • η)) : ℂ) = (Real.fourierChar (inner ℝ x (lam • η)) : ℂ) := hfc_star
      rw [hfc']; ring
    rw [hcm1, hcm2, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hcoef]; ring
  rw [hpt, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure R3))
      (f := fun ξ : R3 => ‖ξ‖ ^ 2 * (FourierTransform.fourier (B : R3 → ℂ) ξ *
        star (FourierTransform.fourier (χ_sc : R3 → ℂ) ξ)).re)
      lam (hR := hlam.le), finrank_R3_lp, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero 3 hlam.ne'), one_mul]

-- Single-profile L^6 cross-term vanishing: ∫ ‖ψ n‖^5 ‖B n‖ + ∫ ‖ψ n‖ ‖B n‖^5 → 0

set_option maxHeartbeats 800000 in
lemma L6_cross_terms_tendsto_zero (E_B : ℝ) (hEB : 0 < E_B)
    (φ : SchwartzMap R3 ℂ) (ψ B : ℕ → SchwartzMap R3 ℂ)
    (lam : ℕ → ℝ) (x : ℕ → R3) (τ : ℕ → ℝ)
    (hψ : ∀ n, 0 < lam n ∧ ∀ y, (ψ n : R3 → ℂ) y =
      Ufree (-(τ n)) (fun z => ((Real.sqrt (lam n) : ℝ) : ℂ) * φ (lam n • (z - x n))) y)
    (hτ : (∀ n, τ n = 0) ∨ (∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀, M ≤ lam n ^ 2 * τ n) ∨
      (∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀, lam n ^ 2 * τ n ≤ -M))
    (hBE : ∀ n, NLSCritical.energy (B n) ≤ E_B)
    (hW0 : W0Seq B lam x τ) :
    Tendsto (fun n => ∫ y : R3, ‖(ψ n : R3 → ℂ) y‖ ^ 5 * ‖(B n : R3 → ℂ) y‖ +
      ‖(ψ n : R3 → ℂ) y‖ * ‖(B n : R3 → ℂ) y‖ ^ 5) atTop (𝓝 0) := by
  have hB6 : ∀ n, ∫ y : R3, ‖(B n : R3 → ℂ) y‖ ^ 6 ≤ 6 * E_B := fun n => by
    have hE := energy_eq_h1_plus_L6 (B n)
    have hkn : 0 ≤ 2 * Real.pi ^ 2 * h1NormSq (B n) := mul_nonneg (by positivity) (h1NormSq_nonneg (B n))
    have := hBE n; linarith only [hE, hkn, this]
  have hcross_int : ∀ (f g : SchwartzMap R3 ℂ),
      Integrable (fun y : R3 => ‖(f : R3 → ℂ) y‖ ^ 5 * ‖(g : R3 → ℂ) y‖ +
        ‖(f : R3 → ℂ) y‖ * ‖(g : R3 → ℂ) y‖ ^ 5) volume := fun f g => by
    have hf6 : Integrable (fun y : R3 => ‖(f : R3 → ℂ) y‖ ^ 6) volume := (f.memLp 6 volume).integrable_norm_pow (by norm_num)
    have hg6 : Integrable (fun y : R3 => ‖(g : R3 → ℂ) y‖ ^ 6) volume := (g.memLp 6 volume).integrable_norm_pow (by norm_num)
    refine ((hf6.add hg6).const_mul 2).mono'
      (((f.continuous.norm.pow 5).mul g.continuous.norm).add (f.continuous.norm.mul (g.continuous.norm.pow 5))).aestronglyMeasurable
      (of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 := amgm_pow6_51 (norm_nonneg ((f : R3 → ℂ) y)) (norm_nonneg ((g : R3 → ℂ) y)) one_pos
    have h2 := amgm_pow6_51 (norm_nonneg ((g : R3 → ℂ) y)) (norm_nonneg ((f : R3 → ℂ) y)) one_pos
    simp only [inv_one, one_pow, mul_one] at h1 h2
    dsimp only [Pi.add_apply]
    have hnn1 : 0 ≤ ‖(f : R3 → ℂ) y‖ ^ 6 := by positivity
    have hnn2 : 0 ≤ ‖(g : R3 → ℂ) y‖ ^ 6 := by positivity
    linarith only [h1, h2, hnn1, hnn2]
  rcases hτ with hτ0 | hdiv
  · -- Case τ n = 0: pull back into (lam n, x n) frame and use Rellich-Kondrachov on B_R!
    have hψ_z : ∀ n y, (ψ n : R3 → ℂ) y = ((Real.sqrt (lam n) : ℝ) : ℂ) * φ (lam n • (y - x n)) := fun n y => by
      obtain ⟨φ_sc, hφ_sc⟩ := schwartz_rescale_translate φ (hψ n).1 (x n)
      have h1 := (hψ n).2 y
      rw [hτ0 n, neg_zero] at h1
      have hφ_eq : (fun z => ((Real.sqrt (lam n) : ℝ) : ℂ) * φ (lam n • (z - x n))) = (φ_sc : R3 → ℂ) :=
        funext fun z => (hφ_sc z).symm
      rw [hφ_eq] at h1
      have h2 := U_zero_eq_self φ_sc y
      unfold Ufree at h1; rw [h1, h2, hφ_sc y]
    -- Choose pullback sequence Btilde n
    have hex_Bt : ∀ n, ∃ Bt : SchwartzMap R3 ℂ,
        (∀ z : R3, (Bt : R3 → ℂ) z = ((Real.sqrt (lam n)⁻¹ : ℝ) : ℂ) * B n (x n + (lam n)⁻¹ • z)) ∧
        NLSCritical.energy (Bt : R3 → ℂ) = NLSCritical.energy (B n : R3 → ℂ) ∧
        (∀ χ : SchwartzMap R3 ℂ, h1Inner Bt χ = W0Int (B n) (lam n) (x n) 0 χ) := fun n =>
      pull_back_schwartz (B n) (hψ n).1 (x n)
    choose Bt hBt_apply hBt_E hBt_W using hex_Bt
    have hBt_EB : ∀ n, NLSCritical.energy (Bt n) ≤ E_B := fun n => by rw [hBt_E n]; exact hBE n
    have hBt_W0 : ∀ χ : SchwartzMap R3 ℂ, Tendsto (fun n => h1Inner (Bt n) χ) atTop (𝓝 0) := fun χ => by
      have h := hW0 χ
      refine h.congr fun n => ?_
      rw [hτ0 n, hBt_W n χ]
    have hchange : ∀ n, ∫ y : R3, (‖(ψ n : R3 → ℂ) y‖ ^ 5 * ‖(B n : R3 → ℂ) y‖ +
        ‖(ψ n : R3 → ℂ) y‖ * ‖(B n : R3 → ℂ) y‖ ^ 5) =
        ∫ z : R3, (‖(φ : R3 → ℂ) z‖ ^ 5 * ‖(Bt n : R3 → ℂ) z‖ +
          ‖(φ : R3 → ℂ) z‖ * ‖(Bt n : R3 → ℂ) z‖ ^ 5) := fun n => by
      have hlam_n := (hψ n).1
      have hpt : ∀ y : R3,
          ‖(ψ n : R3 → ℂ) y‖ ^ 5 * ‖(B n : R3 → ℂ) y‖ + ‖(ψ n : R3 → ℂ) y‖ * ‖(B n : R3 → ℂ) y‖ ^ 5 =
          lam n ^ 3 * (‖(φ : R3 → ℂ) (lam n • (y - x n))‖ ^ 5 * ‖(Bt n : R3 → ℂ) (lam n • (y - x n))‖ +
            ‖(φ : R3 → ℂ) (lam n • (y - x n))‖ * ‖(Bt n : R3 → ℂ) (lam n • (y - x n))‖ ^ 5) := fun y => by
        rw [hψ_z n y, hBt_apply n (lam n • (y - x n))]
        have harg : x n + (lam n)⁻¹ • (lam n • (y - x n)) = y := by
          rw [smul_smul, inv_mul_cancel₀ hlam_n.ne', one_smul, add_sub_cancel]
        rw [harg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (Real.sqrt_pos.mpr hlam_n), abs_of_pos (Real.sqrt_pos.mpr (inv_pos.mpr hlam_n)), Real.sqrt_inv]
        have hsq : Real.sqrt (lam n) ^ 2 = lam n := Real.sq_sqrt hlam_n.le
        have hsr : Real.sqrt (lam n) ≠ 0 := (Real.sqrt_pos.mpr hlam_n).ne'
        rw [mul_pow, mul_pow]
        have h1 : Real.sqrt (lam n) ^ 5 = lam n ^ 2 * Real.sqrt (lam n) := by
          calc Real.sqrt (lam n) ^ 5 = (Real.sqrt (lam n) ^ 2) ^ 2 * Real.sqrt (lam n) := by ring
            _ = lam n ^ 2 * Real.sqrt (lam n) := by rw [hsq]
        have h2 : (Real.sqrt (lam n))⁻¹ ^ 5 = (lam n ^ 2 * Real.sqrt (lam n))⁻¹ := by
          rw [inv_pow, h1]
        rw [h1, h2]
        field_simp [hlam_n.ne', hsr]; rw [hsq]
      simp_rw [hpt]
      rw [integral_const_mul,
        integral_sub_right_eq_self (μ := (volume : Measure R3))
          (fun y : R3 => ‖(φ : R3 → ℂ) (lam n • y)‖ ^ 5 * ‖(Bt n : R3 → ℂ) (lam n • y)‖ +
            ‖(φ : R3 → ℂ) (lam n • y)‖ * ‖(Bt n : R3 → ℂ) (lam n • y)‖ ^ 5) (x n),
        Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure R3))
          (f := fun z : R3 => ‖(φ : R3 → ℂ) z‖ ^ 5 * ‖(Bt n : R3 → ℂ) z‖ +
            ‖(φ : R3 → ℂ) z‖ * ‖(Bt n : R3 → ℂ) z‖ ^ 5) (lam n) (hR := hlam_n.le),
        finrank_R3_lp, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hlam_n.ne'), one_mul]
    rw [Metric.tendsto_atTop]
    intro ε hε
    -- Choose c_out small for exterior Young bound, then R large so ∫_{‖z‖ > R} ‖φ‖^6 is tiny
    set c_out : ℝ := (ε / (40 * E_B)) ^ (1 / 6 : ℝ)
    have hco_pos : 0 < c_out := by positivity
    have hco6 : 5 * c_out ^ 6 / 6 * (6 * E_B) = 3 * ε / 24 := by
      dsimp only [c_out]
      rw [← Real.rpow_natCast ((ε / (40 * E_B)) ^ (1 / 6 : ℝ)), ← Real.rpow_mul (by positivity)]
      norm_num
      field_simp [hEB.ne']; norm_num
    set c_out2 : ℝ := (40 * E_B / ε) ^ (1 / 30 : ℝ)
    have hco2_pos : 0 < c_out2 := by positivity
    have hco2_30 : (c_out2⁻¹ ^ 30 / 6) * (6 * E_B) = ε / 40 := by
      dsimp only [c_out2]
      rw [inv_pow, ← Real.rpow_natCast ((40 * E_B / ε) ^ (1 / 30 : ℝ)), ← Real.rpow_mul (by positivity)]
      norm_num
      field_simp [hEB.ne', hε.ne']
    -- Exterior tail of ‖φ‖^6 → 0 as R → ∞
    have hφ6_int : Integrable (fun z : R3 => ‖(φ : R3 → ℂ) z‖ ^ 6) volume := (φ.memLp 6 volume).integrable_norm_pow (by norm_num)
    have htail : Tendsto (fun R : ℝ => ∫ z : R3, Set.indicator (Metric.closedBall (0 : R3) R)ᶜ (fun z => ‖(φ : R3 → ℂ) z‖ ^ 6) z) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _z : R3, (0 : ℝ) by simp]
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun z => ‖(φ : R3 → ℂ) z‖ ^ 6) ?_ ?_ hφ6_int ?_
      · exact Eventually.of_forall fun R => hφ6_int.aestronglyMeasurable.indicator measurableSet_closedBall.compl
      · exact Eventually.of_forall fun R => of_forall fun z => by
          rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _)]
          by_cases h : z ∈ (Metric.closedBall (0 : R3) R)ᶜ <;> simp [h]
      · exact of_forall fun z => tendsto_const_nhds.congr' (by
          filter_upwards [Filter.eventually_gt_atTop ‖z‖] with R hR
          rw [Set.indicator_of_notMem]; simp [Metric.mem_closedBall, dist_zero_right, hR.le])
    set K_out : ℝ := c_out⁻¹ ^ 30 / 6 + 5 * c_out2 ^ 6 / 6 + 1
    have hKout_pos : 0 < K_out := by positivity
    rw [Metric.tendsto_atTop] at htail
    obtain ⟨R₀, hR₀⟩ := htail (ε / (8 * K_out)) (by positivity)
    set R : ℝ := max R₀ 1
    have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hR_tail : ∫ z in (Metric.closedBall (0 : R3) R)ᶜ, ‖(φ : R3 → ℂ) z‖ ^ 6 < ε / (8 * K_out) := by
      have h1 := hR₀ R (le_max_left _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ =>
        Set.indicator_nonneg (fun _ _ => by positivity) _),
        integral_indicator measurableSet_closedBall.compl] at h1
      exact h1
    -- Interior parameters
    obtain ⟨Mφ, hMφ⟩ := φ.decay' 0 0
    have hMφ_nn : 0 ≤ Mφ := by have h := hMφ 0; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h; exact le_trans (norm_nonneg _) h
    set Mφ1 : ℝ := Mφ + 1
    have hMφ1_pos : 0 < Mφ1 := by positivity
    set Iφ10 : ℝ := ∫ z : R3, ‖(φ : R3 → ℂ) z‖ ^ 10
    have hIφ10_nn : 0 ≤ Iφ10 := integral_nonneg fun _ => by positivity
    have hφ10_int : Integrable (fun z : R3 => ‖(φ : R3 → ℂ) z‖ ^ 10) volume := (φ.memLp 10 volume).integrable_norm_pow (by norm_num)
    let c_in1 : ℝ := ε / (8 * (Iφ10 + 1))
    have hci1_pos : 0 < c_in1 := div_pos hε (mul_pos (by norm_num) (by linarith only [hIφ10_nn]))
    let c_in2 : ℝ := (ε / (36 * Mφ1 * E_B)) ^ (1 / 4 : ℝ)
    have hci2_pos : 0 < c_in2 := Real.rpow_pos_of_pos (div_pos hε (by positivity)) _
    have hci2_4 : Mφ1 * (3 * c_in2 ^ 4 / 4) * (6 * E_B) = ε / 8 := by
      dsimp only [c_in2]
      rw [← Real.rpow_natCast ((ε / (36 * Mφ1 * E_B)) ^ (1 / 4 : ℝ)), ← Real.rpow_mul (div_pos hε (by positivity)).le]
      norm_num
      field_simp [hMφ1_pos.ne', hEB.ne']; ring
    let K_L2 : ℝ := 1 / (2 * c_in1) + Mφ1 * (c_in2⁻¹ ^ 12 / 4) + 1
    have hKL2_pos : 0 < K_L2 := by
      have h1 : 0 < 1 / (2 * c_in1) := div_pos one_pos (mul_pos two_pos hci1_pos)
      have h2 : 0 ≤ Mφ1 * (c_in2⁻¹ ^ 12 / 4) := mul_nonneg hMφ1_pos.le (div_nonneg (pow_nonneg (inv_pos.mpr hci2_pos).le 12) (by norm_num))
      dsimp only [K_L2]; linarith only [h1, h2]
    -- Apply Rellich-Kondrachov to Bt on closedBall 0 R!
    have hrel := rellich_ball_L2_tendsto_zero E_B R hEB hR_pos Bt hBt_EB hBt_W0
    rw [Metric.tendsto_atTop] at hrel
    obtain ⟨N₀, hN₀⟩ := hrel (ε / (8 * K_L2)) (div_pos hε (mul_pos (by norm_num) hKL2_pos))
    refine ⟨N₀, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => by positivity), hchange n]
    have hBt6 : ∫ z : R3, ‖(Bt n : R3 → ℂ) z‖ ^ 6 ≤ 6 * E_B := by
      have hE := energy_eq_h1_plus_L6 (Bt n)
      have hkn : 0 ≤ 2 * Real.pi ^ 2 * h1NormSq (Bt n) := mul_nonneg (by positivity) (h1NormSq_nonneg (Bt n))
      have := hBt_EB n; linarith only [hE, hkn, this]
    have hBt6_int : Integrable (fun z : R3 => ‖(Bt n : R3 → ℂ) z‖ ^ 6) volume :=
      ((Bt n).memLp 6 volume).integrable_norm_pow (by norm_num)
    have hBt2_int : Integrable (fun z : R3 => ‖(Bt n : R3 → ℂ) z‖ ^ 2) volume :=
      ((Bt n).memLp 2 volume).norm.integrable_sq
    rw [← integral_add_compl measurableSet_closedBall (hcross_int φ (Bt n))]
    -- Interior bound
    have hin_le : ∫ z in Metric.closedBall (0 : R3) R,
        (‖(φ : R3 → ℂ) z‖ ^ 5 * ‖(Bt n : R3 → ℂ) z‖ + ‖(φ : R3 → ℂ) z‖ * ‖(Bt n : R3 → ℂ) z‖ ^ 5) ≤
        ε / 4 + K_L2 * ∫ z in Metric.closedBall (0 : R3) R, ‖(Bt n : R3 → ℂ) z‖ ^ 2 := by
      have hrhs_int : IntegrableOn (fun z : R3 =>
          (c_in1 / 2) * ‖(φ : R3 → ℂ) z‖ ^ 10 +
          (Mφ1 * (3 * c_in2 ^ 4 / 4)) * ‖(Bt n : R3 → ℂ) z‖ ^ 6 +
          K_L2 * ‖(Bt n : R3 → ℂ) z‖ ^ 2) (Metric.closedBall (0 : R3) R) volume :=
        (((hφ10_int.const_mul _).add (hBt6_int.const_mul _)).add (hBt2_int.const_mul _)).integrableOn
      have hmono := setIntegral_mono_on (hcross_int φ (Bt n)).integrableOn hrhs_int measurableSet_closedBall fun z _ => by
        have ht1 : ‖(φ : R3 → ℂ) z‖ ^ 5 * ‖(Bt n : R3 → ℂ) z‖ ≤
            (c_in1 / 2) * ‖(φ : R3 → ℂ) z‖ ^ 10 + (1 / (2 * c_in1)) * ‖(Bt n : R3 → ℂ) z‖ ^ 2 := by
          have hq : 0 ≤ (Real.sqrt c_in1 * ‖(φ : R3 → ℂ) z‖ ^ 5 - ‖(Bt n : R3 → ℂ) z‖ / Real.sqrt c_in1) ^ 2 := sq_nonneg _
          have hsc : Real.sqrt c_in1 ≠ 0 := (Real.sqrt_pos.mpr hci1_pos).ne'
          have hsq : Real.sqrt c_in1 ^ 2 = c_in1 := Real.sq_sqrt hci1_pos.le
          have hid : (Real.sqrt c_in1 * ‖(φ : R3 → ℂ) z‖ ^ 5 - ‖(Bt n : R3 → ℂ) z‖ / Real.sqrt c_in1) ^ 2 =
              2 * ((c_in1 / 2) * ‖(φ : R3 → ℂ) z‖ ^ 10) -
              2 * (‖(φ : R3 → ℂ) z‖ ^ 5 * ‖(Bt n : R3 → ℂ) z‖) +
              2 * ((1 / (2 * c_in1)) * ‖(Bt n : R3 → ℂ) z‖ ^ 2) := by field_simp [hsc, hci1_pos.ne']; rw [hsq]; ring
          linarith only [hq, hid]
        have hφ_le : ‖(φ : R3 → ℂ) z‖ ≤ Mφ1 := by
          have h : ‖(φ : R3 → ℂ) z‖ ≤ Mφ := by
            have h' := hMφ z; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h'; exact h'
          dsimp only [Mφ1]; linarith only [h]
        have ht2 : ‖(φ : R3 → ℂ) z‖ * ‖(Bt n : R3 → ℂ) z‖ ^ 5 ≤
            Mφ1 * ((c_in2⁻¹ ^ 12 / 4) * ‖(Bt n : R3 → ℂ) z‖ ^ 2 + (3 * c_in2 ^ 4 / 4) * ‖(Bt n : R3 → ℂ) z‖ ^ 6) := by
          have h1 := mul_le_mul_of_nonneg_right hφ_le (pow_nonneg (norm_nonneg ((Bt n : R3 → ℂ) z)) 5)
          have h2 := mul_le_mul_of_nonneg_left (amgm_pow5_26 (norm_nonneg ((Bt n : R3 → ℂ) z)) hci2_pos) hMφ1_pos.le
          exact h1.trans h2
        have hKL : (1 / (2 * c_in1) + Mφ1 * (c_in2⁻¹ ^ 12 / 4)) * ‖(Bt n : R3 → ℂ) z‖ ^ 2 ≤ K_L2 * ‖(Bt n : R3 → ℂ) z‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by dsimp only [K_L2]; linarith) (sq_nonneg _)
        have h2e : Mφ1 * ((c_in2⁻¹ ^ 12 / 4) * ‖(Bt n : R3 → ℂ) z‖ ^ 2 + (3 * c_in2 ^ 4 / 4) * ‖(Bt n : R3 → ℂ) z‖ ^ 6) =
            Mφ1 * (c_in2⁻¹ ^ 12 / 4) * ‖(Bt n : R3 → ℂ) z‖ ^ 2 + Mφ1 * (3 * c_in2 ^ 4 / 4) * ‖(Bt n : R3 → ℂ) z‖ ^ 6 := by ring
        have hKLe : (1 / (2 * c_in1) + Mφ1 * (c_in2⁻¹ ^ 12 / 4)) * ‖(Bt n : R3 → ℂ) z‖ ^ 2 =
            1 / (2 * c_in1) * ‖(Bt n : R3 → ℂ) z‖ ^ 2 + Mφ1 * (c_in2⁻¹ ^ 12 / 4) * ‖(Bt n : R3 → ℂ) z‖ ^ 2 := by ring
        linarith only [ht1, ht2, hKL, h2e, hKLe]
      have hint_12 : IntegrableOn (fun z : R3 => (c_in1 / 2) * ‖(φ : R3 → ℂ) z‖ ^ 10 +
          (Mφ1 * (3 * c_in2 ^ 4 / 4)) * ‖(Bt n : R3 → ℂ) z‖ ^ 6) (Metric.closedBall (0 : R3) R) volume :=
        ((hφ10_int.const_mul _).add (hBt6_int.const_mul _)).integrableOn
      rw [integral_add hint_12 (hBt2_int.const_mul _).integrableOn,
        integral_add (hφ10_int.const_mul _).integrableOn (hBt6_int.const_mul _).integrableOn,
        integral_const_mul, integral_const_mul, integral_const_mul] at hmono
      have h10 : (c_in1 / 2) * ∫ z in Metric.closedBall (0 : R3) R, ‖(φ : R3 → ℂ) z‖ ^ 10 ≤ ε / 16 := by
        have hs := setIntegral_le_integral (s := Metric.closedBall (0 : R3) R) hφ10_int (of_forall fun _ => by positivity)
        have hci1_half : 0 ≤ c_in1 / 2 := div_nonneg hci1_pos.le (by norm_num)
        have h1 : (c_in1 / 2) * Iφ10 ≤ (c_in1 / 2) * (Iφ10 + 1) := mul_le_mul_of_nonneg_left (by linarith) hci1_half
        have h2 : (c_in1 / 2) * (Iφ10 + 1) = ε / 16 := by
          have hne : Iφ10 + 1 ≠ 0 := by linarith only [hIφ10_nn]
          dsimp only [c_in1]; field_simp [hne]; ring
        have h3 := mul_le_mul_of_nonneg_left hs hci1_half
        linarith only [h3, h1, h2]
      have h6 : (Mφ1 * (3 * c_in2 ^ 4 / 4)) * ∫ z in Metric.closedBall (0 : R3) R, ‖(Bt n : R3 → ℂ) z‖ ^ 6 ≤ ε / 8 := by
        have hs := setIntegral_le_integral (s := Metric.closedBall (0 : R3) R) hBt6_int (of_forall fun _ => by positivity)
        have h1 := mul_le_mul_of_nonneg_left (hs.trans hBt6) (by positivity : 0 ≤ Mφ1 * (3 * c_in2 ^ 4 / 4))
        linarith only [h1, hci2_4]
      linarith only [hmono, h10, h6, hε]
    -- Exterior bound
    have hout_le : ∫ z in (Metric.closedBall (0 : R3) R)ᶜ,
        (‖(φ : R3 → ℂ) z‖ ^ 5 * ‖(Bt n : R3 → ℂ) z‖ + ‖(φ : R3 → ℂ) z‖ * ‖(Bt n : R3 → ℂ) z‖ ^ 5) ≤
        K_out * (∫ z in (Metric.closedBall (0 : R3) R)ᶜ, ‖(φ : R3 → ℂ) z‖ ^ 6) + (3 * ε / 24 + ε / 40) := by
      have hrhs_int : IntegrableOn (fun z : R3 =>
          K_out * ‖(φ : R3 → ℂ) z‖ ^ 6 +
          (5 * c_out ^ 6 / 6 + c_out2⁻¹ ^ 30 / 6) * ‖(Bt n : R3 → ℂ) z‖ ^ 6) (Metric.closedBall (0 : R3) R)ᶜ volume :=
        ((hφ6_int.const_mul _).add (hBt6_int.const_mul _)).integrableOn
      have hmono := setIntegral_mono_on (hcross_int φ (Bt n)).integrableOn hrhs_int measurableSet_closedBall.compl fun z _ => by
        have ht1 := amgm_pow6_51 (norm_nonneg ((Bt n : R3 → ℂ) z)) (norm_nonneg ((φ : R3 → ℂ) z)) hco2_pos
        have ht2 := amgm_pow6_51 (norm_nonneg ((φ : R3 → ℂ) z)) (norm_nonneg ((Bt n : R3 → ℂ) z)) hco_pos
        have hK : (c_out⁻¹ ^ 30 / 6 + 5 * c_out2 ^ 6 / 6) * ‖(φ : R3 → ℂ) z‖ ^ 6 ≤ K_out * ‖(φ : R3 → ℂ) z‖ ^ 6 :=
          mul_le_mul_of_nonneg_right (by dsimp only [K_out]; linarith) (by positivity)
        have hc : ‖(φ : R3 → ℂ) z‖ ^ 5 * ‖(Bt n : R3 → ℂ) z‖ = ‖(Bt n : R3 → ℂ) z‖ * ‖(φ : R3 → ℂ) z‖ ^ 5 := mul_comm _ _
        have he1 : (c_out⁻¹ ^ 30 / 6 + 5 * c_out2 ^ 6 / 6) * ‖(φ : R3 → ℂ) z‖ ^ 6 =
            (c_out⁻¹ ^ 30 / 6) * ‖(φ : R3 → ℂ) z‖ ^ 6 + (5 * c_out2 ^ 6 / 6) * ‖(φ : R3 → ℂ) z‖ ^ 6 := by ring
        have he2 : (5 * c_out ^ 6 / 6 + c_out2⁻¹ ^ 30 / 6) * ‖(Bt n : R3 → ℂ) z‖ ^ 6 =
            (5 * c_out ^ 6 / 6) * ‖(Bt n : R3 → ℂ) z‖ ^ 6 + (c_out2⁻¹ ^ 30 / 6) * ‖(Bt n : R3 → ℂ) z‖ ^ 6 := by ring
        linarith only [ht1, ht2, hK, hc, he1, he2]
      rw [integral_add (hφ6_int.const_mul _).integrableOn (hBt6_int.const_mul _).integrableOn,
        integral_const_mul, integral_const_mul] at hmono
      have hB_out := (setIntegral_le_integral (s := (Metric.closedBall (0 : R3) R)ᶜ) hBt6_int (of_forall fun _ => by positivity)).trans hBt6
      have hB_mul := mul_le_mul_of_nonneg_left hB_out (by positivity : 0 ≤ 5 * c_out ^ 6 / 6 + c_out2⁻¹ ^ 30 / 6)
      have heB : (5 * c_out ^ 6 / 6 + c_out2⁻¹ ^ 30 / 6) * (6 * E_B) =
          5 * c_out ^ 6 / 6 * (6 * E_B) + (c_out2⁻¹ ^ 30 / 6) * (6 * E_B) := by ring
      linarith only [hmono, hB_mul, hco6, hco2_30, heB]
    have hL2_lt := hN₀ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hL2_lt
    have hL2_term : K_L2 * ∫ z in Metric.closedBall (0 : R3) R, ‖(Bt n : R3 → ℂ) z‖ ^ 2 < ε / 8 := by
      have h := mul_lt_mul_of_pos_left hL2_lt hKL2_pos
      have heq : K_L2 * (ε / (8 * K_L2)) = ε / 8 := by field_simp [hKL2_pos.ne']
      linarith only [h, heq]
    have htail_term : K_out * ∫ z in (Metric.closedBall (0 : R3) R)ᶜ, ‖(φ : R3 → ℂ) z‖ ^ 6 < ε / 8 := by
      have h := mul_lt_mul_of_pos_left hR_tail hKout_pos
      have heq : K_out * (ε / (8 * K_out)) = ε / 8 := by field_simp [hKout_pos.ne']
      linarith only [h, heq]
    linarith only [hin_le, hout_le, hL2_term, htail_term, hε]
  · -- Case |lam^2 * τ| → ∞: ∫ ‖ψ n‖^6 → 0, so elementary Young kills both cross terms!
    have hψ6_lim := L6_profile_dispersive_tendsto_zero φ ψ lam x τ hψ hdiv
    rw [Metric.tendsto_atTop] at hψ6_lim ⊢
    intro ε hε
    set c1 : ℝ := (ε / (20 * E_B)) ^ (1 / 6 : ℝ)
    have hc1_pos : 0 < c1 := by positivity
    have hc1_6 : 5 * c1 ^ 6 / 6 * (6 * E_B) = ε / 4 := by
      dsimp only [c1]; rw [← Real.rpow_natCast ((ε / (20 * E_B)) ^ (1 / 6 : ℝ)), ← Real.rpow_mul (by positivity)]
      norm_num
      field_simp [hEB.ne']; norm_num
    set c2 : ℝ := (24 * E_B / ε) ^ (1 / 30 : ℝ)
    have hc2_pos : 0 < c2 := by positivity
    have hc2_30 : (c2⁻¹ ^ 30 / 6) * (6 * E_B) = ε / 24 := by
      dsimp only [c2]; rw [inv_pow, ← Real.rpow_natCast ((24 * E_B / ε) ^ (1 / 30 : ℝ)), ← Real.rpow_mul (by positivity)]
      norm_num
      field_simp [hEB.ne', hε.ne']
    set K_ψ : ℝ := c1⁻¹ ^ 30 / 6 + 5 * c2 ^ 6 / 6 + 1
    have hKψ_pos : 0 < K_ψ := by positivity
    obtain ⟨N₀, hN₀⟩ := hψ6_lim (ε / (4 * K_ψ)) (by positivity)
    refine ⟨N₀, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => by positivity)]
    have hψ6_int : Integrable (fun y : R3 => ‖(ψ n : R3 → ℂ) y‖ ^ 6) volume :=
      ((ψ n).memLp 6 volume).integrable_norm_pow (by norm_num)
    have hB6_int : Integrable (fun y : R3 => ‖(B n : R3 → ℂ) y‖ ^ 6) volume :=
      ((B n).memLp 6 volume).integrable_norm_pow (by norm_num)
    have hrhs_c2 : Integrable (fun y : R3 => K_ψ * ‖(ψ n : R3 → ℂ) y‖ ^ 6 +
        (5 * c1 ^ 6 / 6 + c2⁻¹ ^ 30 / 6) * ‖(B n : R3 → ℂ) y‖ ^ 6) volume :=
      (hψ6_int.const_mul K_ψ).add (hB6_int.const_mul (5 * c1 ^ 6 / 6 + c2⁻¹ ^ 30 / 6))
    have hmono := integral_mono (hcross_int (ψ n) (B n)) hrhs_c2 fun y => by
      have ht1 := amgm_pow6_51 (norm_nonneg ((B n : R3 → ℂ) y)) (norm_nonneg ((ψ n : R3 → ℂ) y)) hc2_pos
      have ht2 := amgm_pow6_51 (norm_nonneg ((ψ n : R3 → ℂ) y)) (norm_nonneg ((B n : R3 → ℂ) y)) hc1_pos
      have hK : (c1⁻¹ ^ 30 / 6 + 5 * c2 ^ 6 / 6) * ‖(ψ n : R3 → ℂ) y‖ ^ 6 ≤ K_ψ * ‖(ψ n : R3 → ℂ) y‖ ^ 6 :=
        mul_le_mul_of_nonneg_right (by dsimp only [K_ψ]; linarith) (by positivity)
      have hc : ‖(ψ n : R3 → ℂ) y‖ ^ 5 * ‖(B n : R3 → ℂ) y‖ = ‖(B n : R3 → ℂ) y‖ * ‖(ψ n : R3 → ℂ) y‖ ^ 5 := mul_comm _ _
      have he1 : (c1⁻¹ ^ 30 / 6 + 5 * c2 ^ 6 / 6) * ‖(ψ n : R3 → ℂ) y‖ ^ 6 =
          (c1⁻¹ ^ 30 / 6) * ‖(ψ n : R3 → ℂ) y‖ ^ 6 + (5 * c2 ^ 6 / 6) * ‖(ψ n : R3 → ℂ) y‖ ^ 6 := by ring
      have he2 : (5 * c1 ^ 6 / 6 + c2⁻¹ ^ 30 / 6) * ‖(B n : R3 → ℂ) y‖ ^ 6 =
          (5 * c1 ^ 6 / 6) * ‖(B n : R3 → ℂ) y‖ ^ 6 + (c2⁻¹ ^ 30 / 6) * ‖(B n : R3 → ℂ) y‖ ^ 6 := by ring
      linarith only [ht1, ht2, hK, hc, he1, he2]
    rw [integral_add (hψ6_int.const_mul _) (hB6_int.const_mul _), integral_const_mul, integral_const_mul] at hmono
    have h1 := hN₀ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => by positivity)] at h1
    have hψ_term : K_ψ * ∫ y : R3, ‖(ψ n : R3 → ℂ) y‖ ^ 6 < ε / 4 := by
      have h := mul_lt_mul_of_pos_left h1 hKψ_pos
      have heq : K_ψ * (ε / (4 * K_ψ)) = ε / 4 := by field_simp [hKψ_pos.ne']
      linarith only [h, heq]
    have hB_term : (5 * c1 ^ 6 / 6 + c2⁻¹ ^ 30 / 6) * ∫ y : R3, ‖(B n : R3 → ℂ) y‖ ^ 6 ≤ ε / 4 + ε / 24 := by
      have hm := mul_le_mul_of_nonneg_left (hB6 n) (by positivity : 0 ≤ 5 * c1 ^ 6 / 6 + c2⁻¹ ^ 30 / 6)
      have heB : (5 * c1 ^ 6 / 6 + c2⁻¹ ^ 30 / 6) * (6 * E_B) =
          5 * c1 ^ 6 / 6 * (6 * E_B) + (c2⁻¹ ^ 30 / 6) * (6 * E_B) := by ring
      linarith only [hm, hc1_6, hc2_30, heB]
    linarith only [hmono, hψ_term, hB_term, hε]


-- =========================================================================
-- Conjunct 2: 3-term orthogonal energy decoupling
-- =========================================================================

set_option maxHeartbeats 800000 in
lemma norm_three_pow6_diff_le (a b c : ℂ) {s : ℝ} (hs : 0 < s) :
    |(‖b + c‖ ^ 6 - ‖a + b + c‖ ^ 6) - (‖b‖ ^ 6 - ‖a + b‖ ^ 6)| ≤
      24300 * ((1 + s⁻¹ ^ 6 / 6) * (‖a‖ ^ 5 * ‖c‖ + ‖a‖ * ‖c‖ ^ 5) + (2 / 3 : ℝ) * s ^ 3 * ‖b‖ ^ 6) := by
  set X : ℝ := ‖b‖ ^ 2
  set Y : ℝ := 2 * (a * star b).re + ‖a‖ ^ 2
  set Z : ℝ := 2 * (c * star b).re + ‖c‖ ^ 2
  set W : ℝ := 2 * (a * star c).re
  have hnsq : ∀ u v : ℂ, ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * (u * star v).re + ‖v‖ ^ 2 := fun u v => by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_add]
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hB2 : ‖b‖ ^ 2 = X := rfl
  have hAB2 : ‖a + b‖ ^ 2 = X + Y := by rw [hnsq a b]; dsimp only [X, Y]; ring
  have hBC2 : ‖b + c‖ ^ 2 = X + Z := by
    rw [add_comm b c, hnsq c b]; dsimp only [X, Z]; ring
  have hABC2 : ‖a + b + c‖ ^ 2 = X + Y + Z + W := by
    rw [show a + b + c = a + (b + c) by ring, hnsq a (b + c), hBC2, star_add, mul_add, Complex.add_re]
    dsimp only [X, Y, Z, W]; ring
  have hpow6 : ∀ z : ℂ, ‖z‖ ^ 6 = (‖z‖ ^ 2) ^ 3 := fun z => by ring
  have hid : (‖b + c‖ ^ 6 - ‖a + b + c‖ ^ 6) - (‖b‖ ^ 6 - ‖a + b‖ ^ 6) =
      -(6 * X * Y * Z + 3 * Y ^ 2 * Z + 3 * Y * Z ^ 2 + 3 * W * (X + Y + Z) ^ 2 +
        3 * W ^ 2 * (X + Y + Z) + W ^ 3) := by
    rw [hpow6, hpow6, hpow6, hpow6, hB2, hAB2, hBC2, hABC2]; ring
  rw [hid, abs_neg]
  set M : ℝ := ‖a‖ + ‖b‖ + ‖c‖
  have hM_nn : 0 ≤ M := by positivity
  have haM : ‖a‖ ≤ M := by dsimp only [M]; linarith [norm_nonneg b, norm_nonneg c]
  have hbM : ‖b‖ ≤ M := by dsimp only [M]; linarith [norm_nonneg a, norm_nonneg c]
  have hcM : ‖c‖ ≤ M := by dsimp only [M]; linarith [norm_nonneg a, norm_nonneg b]
  have hX : |X| ≤ M ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) hbM 2
  have hY : |Y| ≤ 2 * ‖a‖ * M := by
    dsimp only [Y]
    have hre : |(a * star b).re| ≤ ‖a‖ * ‖b‖ := by
      calc _ ≤ ‖a * star b‖ := Complex.abs_re_le_norm _
        _ = ‖a‖ * ‖b‖ := by rw [norm_mul, norm_star]
    have h1 := abs_add_le (2 * (a * star b).re) (‖a‖ ^ 2)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg ‖a‖)] at h1
    nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg c]
  have hZ : |Z| ≤ 2 * ‖c‖ * M := by
    dsimp only [Z]
    have hre : |(c * star b).re| ≤ ‖c‖ * ‖b‖ := by
      calc _ ≤ ‖c * star b‖ := Complex.abs_re_le_norm _
        _ = ‖c‖ * ‖b‖ := by rw [norm_mul, norm_star]
    have h1 := abs_add_le (2 * (c * star b).re) (‖c‖ ^ 2)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg ‖c‖)] at h1
    nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg c]
  have hW : |W| ≤ 2 * ‖a‖ * ‖c‖ := by
    dsimp only [W]
    have hre : |(a * star c).re| ≤ ‖a‖ * ‖c‖ := by
      calc _ ≤ ‖a * star c‖ := Complex.abs_re_le_norm _
        _ = ‖a‖ * ‖c‖ := by rw [norm_mul, norm_star]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [hre]
  have hY_M : |Y| ≤ 2 * M ^ 2 := by nlinarith [haM, hM_nn]
  have hZ_M : |Z| ≤ 2 * M ^ 2 := by nlinarith [hcM, hM_nn]
  have hW_M : |W| ≤ 2 * M ^ 2 := by nlinarith [haM, hcM, hM_nn]
  have hXYZ : |X + Y + Z| ≤ 5 * M ^ 2 := by
    have h1 := abs_add_le (X + Y) Z
    have h2 := abs_add_le X Y
    linarith only [h1, h2, hX, hY_M, hZ_M]
  have hac : 0 ≤ ‖a‖ * ‖c‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have ht1 : |6 * X * Y * Z| ≤ 24 * (‖a‖ * ‖c‖ * M ^ 4) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have h1 : |X| * |Y| ≤ M ^ 2 * (2 * ‖a‖ * M) := mul_le_mul hX hY (abs_nonneg _) (sq_nonneg _)
    have h2 : |X| * |Y| * |Z| ≤ (M ^ 2 * (2 * ‖a‖ * M)) * (2 * ‖c‖ * M) :=
      mul_le_mul h1 hZ (abs_nonneg _) (by positivity)
    linarith only [h2, show (M ^ 2 * (2 * ‖a‖ * M)) * (2 * ‖c‖ * M) = 4 * (‖a‖ * ‖c‖ * M ^ 4) by ring]
  have ht2 : |3 * Y ^ 2 * Z| ≤ 24 * (‖a‖ * ‖c‖ * M ^ 4) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), sq, abs_mul]
    have h1 : |Y| * |Y| ≤ (2 * M ^ 2) * (2 * ‖a‖ * M) := mul_le_mul hY_M hY (abs_nonneg _) (by positivity)
    have h2 : |Y| * |Y| * |Z| ≤ ((2 * M ^ 2) * (2 * ‖a‖ * M)) * (2 * ‖c‖ * M) :=
      mul_le_mul h1 hZ (abs_nonneg _) (by positivity)
    linarith only [h2, show ((2 * M ^ 2) * (2 * ‖a‖ * M)) * (2 * ‖c‖ * M) = 8 * (‖a‖ * ‖c‖ * M ^ 4) by ring]
  have ht3 : |3 * Y * Z ^ 2| ≤ 24 * (‖a‖ * ‖c‖ * M ^ 4) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), sq, abs_mul]
    have h1 : |Z| * |Z| ≤ (2 * M ^ 2) * (2 * ‖c‖ * M) := mul_le_mul hZ_M hZ (abs_nonneg _) (by positivity)
    have h2 : |Y| * (|Z| * |Z|) ≤ (2 * ‖a‖ * M) * ((2 * M ^ 2) * (2 * ‖c‖ * M)) :=
      mul_le_mul hY h1 (by positivity) (by positivity)
    linarith only [h2, show (2 * ‖a‖ * M) * ((2 * M ^ 2) * (2 * ‖c‖ * M)) = 8 * (‖a‖ * ‖c‖ * M ^ 4) by ring]
  have ht4 : |3 * W * (X + Y + Z) ^ 2| ≤ 150 * (‖a‖ * ‖c‖ * M ^ 4) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow]
    have h1 : |X + Y + Z| ^ 2 ≤ (5 * M ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hXYZ 2
    have h2 : |W| * |X + Y + Z| ^ 2 ≤ (2 * ‖a‖ * ‖c‖) * (5 * M ^ 2) ^ 2 :=
      mul_le_mul hW h1 (sq_nonneg _) (by positivity)
    linarith only [h2, show (2 * ‖a‖ * ‖c‖) * (5 * M ^ 2) ^ 2 = 50 * (‖a‖ * ‖c‖ * M ^ 4) by ring]
  have ht5 : |3 * W ^ 2 * (X + Y + Z)| ≤ 60 * (‖a‖ * ‖c‖ * M ^ 4) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), sq, abs_mul]
    have h1 : |W| * |W| ≤ (2 * M ^ 2) * (2 * ‖a‖ * ‖c‖) := mul_le_mul hW_M hW (abs_nonneg _) (by positivity)
    have h2 : |W| * |W| * |X + Y + Z| ≤ ((2 * M ^ 2) * (2 * ‖a‖ * ‖c‖)) * (5 * M ^ 2) :=
      mul_le_mul h1 hXYZ (abs_nonneg _) (by positivity)
    linarith only [h2, show ((2 * M ^ 2) * (2 * ‖a‖ * ‖c‖)) * (5 * M ^ 2) = 20 * (‖a‖ * ‖c‖ * M ^ 4) by ring]
  have ht6 : |W ^ 3| ≤ 8 * (‖a‖ * ‖c‖ * M ^ 4) := by
    rw [show W ^ 3 = W * W * W by ring, abs_mul, abs_mul]
    have h1 : |W| * |W| ≤ (2 * M ^ 2) * (2 * M ^ 2) := mul_le_mul hW_M hW_M (abs_nonneg _) (by positivity)
    have h2 : |W| * |W| * |W| ≤ ((2 * M ^ 2) * (2 * M ^ 2)) * (2 * ‖a‖ * ‖c‖) :=
      mul_le_mul h1 hW (abs_nonneg _) (by positivity)
    linarith only [h2, show ((2 * M ^ 2) * (2 * M ^ 2)) * (2 * ‖a‖ * ‖c‖) = 8 * (‖a‖ * ‖c‖ * M ^ 4) by ring]
  have hsum_le : |6 * X * Y * Z + 3 * Y ^ 2 * Z + 3 * Y * Z ^ 2 + 3 * W * (X + Y + Z) ^ 2 +
      3 * W ^ 2 * (X + Y + Z) + W ^ 3| ≤ 300 * (‖a‖ * ‖c‖ * M ^ 4) := by
    have h1 := abs_add_le (6 * X * Y * Z + 3 * Y ^ 2 * Z + 3 * Y * Z ^ 2 + 3 * W * (X + Y + Z) ^ 2 + 3 * W ^ 2 * (X + Y + Z)) (W ^ 3)
    have h2 := abs_add_le (6 * X * Y * Z + 3 * Y ^ 2 * Z + 3 * Y * Z ^ 2 + 3 * W * (X + Y + Z) ^ 2) (3 * W ^ 2 * (X + Y + Z))
    have h3 := abs_add_le (6 * X * Y * Z + 3 * Y ^ 2 * Z + 3 * Y * Z ^ 2) (3 * W * (X + Y + Z) ^ 2)
    have h4 := abs_add_le (6 * X * Y * Z + 3 * Y ^ 2 * Z) (3 * Y * Z ^ 2)
    have h5 := abs_add_le (6 * X * Y * Z) (3 * Y ^ 2 * Z)
    have hnn : 0 ≤ ‖a‖ * ‖c‖ * M ^ 4 := by positivity
    linarith only [h1, h2, h3, h4, h5, ht1, ht2, ht3, ht4, ht5, ht6, hnn]
  have hM4 : M ^ 4 ≤ 81 * (‖a‖ ^ 4 + ‖b‖ ^ 4 + ‖c‖ ^ 4) := by
    have hle : M ≤ 3 * max ‖a‖ (max ‖b‖ ‖c‖) := by
      dsimp only [M]
      have h1 : ‖a‖ ≤ max ‖a‖ (max ‖b‖ ‖c‖) := le_max_left _ _
      have h2 : ‖b‖ ≤ max ‖a‖ (max ‖b‖ ‖c‖) := le_trans (le_max_left _ _) (le_max_right _ _)
      have h3 : ‖c‖ ≤ max ‖a‖ (max ‖b‖ ‖c‖) := le_trans (le_max_right _ _) (le_max_right _ _)
      linarith only [h1, h2, h3]
    have hp := pow_le_pow_left₀ hM_nn hle 4
    rw [mul_pow] at hp
    have hm4 : (max ‖a‖ (max ‖b‖ ‖c‖)) ^ 4 ≤ ‖a‖ ^ 4 + ‖b‖ ^ 4 + ‖c‖ ^ 4 := by
      rcases le_total ‖a‖ (max ‖b‖ ‖c‖) with h1 | h1
      · rw [max_eq_right h1]
        rcases le_total ‖b‖ ‖c‖ with h2 | h2
        · rw [max_eq_right h2]; linarith [pow_nonneg (norm_nonneg a) 4, pow_nonneg (norm_nonneg b) 4]
        · rw [max_eq_left h2]; linarith [pow_nonneg (norm_nonneg a) 4, pow_nonneg (norm_nonneg c) 4]
      · rw [max_eq_left h1]; linarith [pow_nonneg (norm_nonneg b) 4, pow_nonneg (norm_nonneg c) 4]
    linarith only [hp, hm4, show (3 : ℝ) ^ 4 = 81 by norm_num]
  have hmid : ‖a‖ * ‖c‖ * ‖b‖ ^ 4 ≤
      (s⁻¹ ^ 6 / 6) * (‖a‖ ^ 5 * ‖c‖ + ‖a‖ * ‖c‖ ^ 5) + (2 / 3 : ℝ) * s ^ 3 * ‖b‖ ^ 6 := by
    set p : ℝ := s⁻¹ ^ 2 * (‖a‖ * ‖c‖)
    set q : ℝ := s * ‖b‖ ^ 2
    have hp_nn : 0 ≤ p := by positivity
    have hq_nn : 0 ≤ q := by positivity
    have hamgm : 3 * (p * q ^ 2) ≤ p ^ 3 + 2 * q ^ 3 := by
      have : 0 ≤ (p - q) ^ 2 * (p + 2 * q) := mul_nonneg (sq_nonneg _) (by linarith)
      nlinarith only [this]
    have hpq : p * q ^ 2 = ‖a‖ * ‖c‖ * ‖b‖ ^ 4 := by
      dsimp only [p, q]; field_simp [hs.ne']
    have hp3 : p ^ 3 = s⁻¹ ^ 6 * (‖a‖ * ‖c‖) ^ 3 := by dsimp only [p]; ring
    have hq3 : q ^ 3 = s ^ 3 * ‖b‖ ^ 6 := by dsimp only [q]; ring
    have h351 : 2 * (‖a‖ * ‖c‖) ^ 3 ≤ ‖a‖ ^ 5 * ‖c‖ + ‖a‖ * ‖c‖ ^ 5 := by
      have : 0 ≤ (‖a‖ ^ 2 - ‖c‖ ^ 2) ^ 2 * (‖a‖ * ‖c‖) := mul_nonneg (sq_nonneg _) hac
      nlinarith only [this]
    have hm := mul_le_mul_of_nonneg_left h351 (by positivity : 0 ≤ s⁻¹ ^ 6)
    rw [hpq, hp3, hq3] at hamgm
    linarith only [hamgm, hm]
  have hstep1 := mul_le_mul_of_nonneg_left hM4 hac
  have hstep2 : ‖a‖ * ‖c‖ * (‖a‖ ^ 4 + ‖b‖ ^ 4 + ‖c‖ ^ 4) ≤
      (1 + s⁻¹ ^ 6 / 6) * (‖a‖ ^ 5 * ‖c‖ + ‖a‖ * ‖c‖ ^ 5) + (2 / 3 : ℝ) * s ^ 3 * ‖b‖ ^ 6 := by
    have heq : ‖a‖ * ‖c‖ * (‖a‖ ^ 4 + ‖b‖ ^ 4 + ‖c‖ ^ 4) =
        (‖a‖ ^ 5 * ‖c‖ + ‖a‖ * ‖c‖ ^ 5) + ‖a‖ * ‖c‖ * ‖b‖ ^ 4 := by ring
    linarith only [heq, hmid]
  have hstep3 := mul_le_mul_of_nonneg_left hstep2 (by norm_num : (0 : ℝ) ≤ 24300)
  have hstep1' := mul_le_mul_of_nonneg_left hstep1 (by norm_num : (0 : ℝ) ≤ 300)
  linarith only [hsum_le, hstep1', hstep3]

lemma energy_sub_le_64 (f g : SchwartzMap R3 ℂ) :
    NLSCritical.energy ((f - g : SchwartzMap R3 ℂ) : R3 → ℂ) ≤
      64 * (NLSCritical.energy (f : R3 → ℂ) + NLSCritical.energy (g : R3 → ℂ)) := by
  rw [energy_eq_h1_plus_L6 (f - g), energy_eq_h1_plus_L6 f, energy_eq_h1_plus_L6 g]
  have hh1 : h1NormSq (f - g) ≤ 2 * (h1NormSq f + h1NormSq g) := by
    unfold h1NormSq
    have hrhs : Integrable (fun ξ : R3 => 2 * (‖ξ‖ ^ 2 * ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ ^ 2 +
        ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ^ 2)) volume :=
      ((freq_kin_integrable f).add (freq_kin_integrable g)).const_mul 2
    have hmono := integral_mono (freq_kin_integrable (f - g)) hrhs fun ξ => by
      rw [fourier_schwartz_sub f g ξ]
      have h1 : ‖FourierTransform.fourier (f : R3 → ℂ) ξ - FourierTransform.fourier (g : R3 → ℂ) ξ‖ ^ 2 ≤
          2 * (‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ ^ 2 + ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ^ 2) := by
        have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (FourierTransform.fourier (f : R3 → ℂ) ξ) (FourierTransform.fourier (g : R3 → ℂ) ξ)) 2
        nlinarith [htri, sq_nonneg (‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ - ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖)]
      have hm := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖ξ‖)
      linarith only [hm]
    rw [integral_const_mul, integral_add (freq_kin_integrable f) (freq_kin_integrable g)] at hmono
    exact hmono
  have hL6 : ∫ y : R3, ‖((f - g : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 6 ≤
      64 * ((∫ y : R3, ‖(f : R3 → ℂ) y‖ ^ 6) + (∫ y : R3, ‖(g : R3 → ℂ) y‖ ^ 6)) := by
    have hf6 : Integrable (fun y : R3 => ‖(f : R3 → ℂ) y‖ ^ 6) volume := (f.memLp 6 volume).integrable_norm_pow (by norm_num)
    have hg6 : Integrable (fun y : R3 => ‖(g : R3 → ℂ) y‖ ^ 6) volume := (g.memLp 6 volume).integrable_norm_pow (by norm_num)
    have hfg6 : Integrable (fun y : R3 => ‖((f - g : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 6) volume :=
      ((f - g).memLp 6 volume).integrable_norm_pow (by norm_num)
    have hrhs6 : Integrable (fun y : R3 => 64 * (‖(f : R3 → ℂ) y‖ ^ 6 + ‖(g : R3 → ℂ) y‖ ^ 6)) volume :=
      (hf6.add hg6).const_mul 64
    have hmono := integral_mono hfg6 hrhs6 fun y => by
      change ‖(f : R3 → ℂ) y - (g : R3 → ℂ) y‖ ^ 6 ≤ 64 * (‖(f : R3 → ℂ) y‖ ^ 6 + ‖(g : R3 → ℂ) y‖ ^ 6)
      have h1 : ‖(f : R3 → ℂ) y - (g : R3 → ℂ) y‖ ≤ 2 * max ‖(f : R3 → ℂ) y‖ ‖(g : R3 → ℂ) y‖ := by
        calc ‖(f : R3 → ℂ) y - (g : R3 → ℂ) y‖ ≤ ‖(f : R3 → ℂ) y‖ + ‖(g : R3 → ℂ) y‖ := norm_sub_le _ _
          _ ≤ max _ _ + max _ _ := add_le_add (le_max_left _ _) (le_max_right _ _)
          _ = 2 * max _ _ := by ring
      have hp := pow_le_pow_left₀ (norm_nonneg _) h1 6
      rw [mul_pow] at hp
      have hm6 : (max ‖(f : R3 → ℂ) y‖ ‖(g : R3 → ℂ) y‖) ^ 6 ≤ ‖(f : R3 → ℂ) y‖ ^ 6 + ‖(g : R3 → ℂ) y‖ ^ 6 := by
        rcases le_total ‖(f : R3 → ℂ) y‖ ‖(g : R3 → ℂ) y‖ with h | h
        · rw [max_eq_right h]; linarith [pow_nonneg (norm_nonneg ((f : R3 → ℂ) y)) 6]
        · rw [max_eq_left h]; linarith [pow_nonneg (norm_nonneg ((g : R3 → ℂ) y)) 6]
      linarith only [hp, hm6, show (2 : ℝ) ^ 6 = 64 by norm_num]
    rw [integral_const_mul, integral_add hf6 hg6] at hmono
    exact hmono
  have h1nn := h1NormSq_nonneg f
  have h2nn := h1NormSq_nonneg g
  have hpi : 0 ≤ 2 * Real.pi ^ 2 := by positivity
  nlinarith only [hh1, hL6, h1nn, h2nn, hpi]

set_option maxHeartbeats 800000 in
lemma keraani_h2_conj2_v2 (J : ℕ) (E_b : ℝ) (hEb : 0 < E_b)
    (φn : SchwartzMap R3 ℂ) (ln : ℕ → ℝ) (xn : ℕ → R3) (tn : ℕ → ℝ)
    (ψn rn : ℕ → SchwartzMap R3 ℂ)
    (φ : Fin J → SchwartzMap R3 ℂ) (l : Fin J → ℕ → ℝ) (x : Fin J → ℕ → R3)
    (t : Fin J → ℕ → ℝ) (ψ : Fin J → ℕ → SchwartzMap R3 ℂ)
    (hψn : ∀ n, 0 < ln n ∧ ∀ y, (ψn n : R3 → ℂ) y =
      Ufree (-(tn n)) (fun z => ((Real.sqrt (ln n) : ℝ) : ℂ) * φn (ln n • (z - xn n))) y)
    (hτn : (∀ n, tn n = 0) ∨ (∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀, M ≤ ln n ^ 2 * tn n) ∨
      (∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀, ln n ^ 2 * tn n ≤ -M))
    (hψ : ∀ j n, 0 < l j n ∧ ∀ y, (ψ j n : R3 → ℂ) y =
      Ufree (-(t j n)) (fun z => ((Real.sqrt (l j n) : ℝ) : ℂ) * φ j (l j n • (z - x j n))) y)
    (horth : ∀ j, OrthPair ln (l j) xn (x j) tn (t j))
    (hrnE : ∀ n, NLSCritical.energy (rn n) ≤ E_b)
    (hprnE : ∀ n, NLSCritical.energy ((ψn n : R3 → ℂ) + (rn n : R3 → ℂ)) ≤ E_b)
    (hallE : ∀ n, NLSCritical.energy ((ψn n : R3 → ℂ) + (rn n : R3 → ℂ) + ((∑ j : Fin J, ψ j n : SchwartzMap R3 ℂ) : R3 → ℂ)) ≤ E_b) :
    ∀ ε > (0 : ℝ), ∃ N₀, ∀ n ≥ N₀,
      NLSCritical.energy ((rn n : R3 → ℂ) + ((∑ j : Fin J, ψ j n : SchwartzMap R3 ℂ) : R3 → ℂ)) -
        NLSCritical.energy ((ψn n : R3 → ℂ) + (rn n : R3 → ℂ) + ((∑ j : Fin J, ψ j n : SchwartzMap R3 ℂ) : R3 → ℂ)) ≤
      NLSCritical.energy (rn n) - NLSCritical.energy ((ψn n : R3 → ℂ) + (rn n : R3 → ℂ)) + ε := by
  let A : ℕ → SchwartzMap R3 ℂ := fun n => ∑ j : Fin J, ψ j n
  have hAE : ∀ n, NLSCritical.energy (A n) ≤ 128 * E_b := fun n => by
    have hsub : A n = (ψn n + rn n + A n) - (ψn n + rn n) := by abel
    have h1 := energy_sub_le_64 (ψn n + rn n + A n) (ψn n + rn n)
    rw [← hsub] at h1
    have h2 : NLSCritical.energy ((ψn n + rn n + A n : SchwartzMap R3 ℂ) : R3 → ℂ) ≤ E_b := hallE n
    have h3 : NLSCritical.energy ((ψn n + rn n : SchwartzMap R3 ℂ) : R3 → ℂ) ≤ E_b := hprnE n
    linarith only [h1, h2, h3]
  have horth_rev : ∀ j : Fin J, OrthPair (l j) ln (x j) xn (t j) tn := fun j M => by
    obtain ⟨N₀, hN₀⟩ := horth j M
    refine ⟨N₀, fun n hn => ?_⟩
    have h1 := hN₀ n hn
    rw [abs_sub_comm, norm_sub_rev] at h1
    have hmul : ln n * l j n = l j n * ln n := mul_comm _ _
    rw [hmul] at h1
    linarith only [h1]
  have hA_W0 : W0Seq A ln xn tn := fun χ => by
    have hsum_lim : Tendsto (fun n => ∑ j : Fin J, W0Int (ψ j n) (ln n) (xn n) (tn n) χ) atTop (𝓝 (∑ _j : Fin J, (0 : ℝ))) :=
      tendsto_finset_sum Finset.univ fun j _ =>
        W0Int_orth_tendsto_zero (φ j) χ (ψ j) (l j) ln (x j) xn (t j) tn (hψ j) (fun n => (hψn n).1) (horth_rev j)
    simp only [Finset.sum_const_zero] at hsum_lim
    refine hsum_lim.congr fun n => ?_
    dsimp only [A]
    have hS : ∀ S : Finset (Fin J),
        (∑ j ∈ S, W0Int (ψ j n) (ln n) (xn n) (tn n) χ) = W0Int (∑ j ∈ S, ψ j n) (ln n) (xn n) (tn n) χ := fun S => by
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]; unfold W0Int
        have hF0 : FourierTransform.fourier ((0 : SchwartzMap R3 ℂ) : R3 → ℂ) = 0 := by
          ext ξ; exact fourier_schwartz_zero ξ
        rw [hF0]; simp
      | @insert j T hjT ihT =>
        rw [Finset.sum_insert hjT, Finset.sum_insert hjT, W0Int_add_left _ _ (hψn n).1, ihT]
    exact hS Finset.univ
  have hkin_lim : Tendsto (fun n => 4 * Real.pi ^ 2 * h1Inner (A n) (ψn n)) atTop (𝓝 0) := by
    have h1 := hA_W0 φn
    have h2 : Tendsto (fun n => h1Inner (A n) (ψn n)) atTop (𝓝 0) :=
      h1.congr fun n => W0Int_eq_h1Inner_profile (A n) φn (ψn n) (hψn n).1 (xn n) (tn n) (hψn n).2
    simpa using tendsto_const_nhds.mul h2
  have hL6_lim := L6_cross_terms_tendsto_zero (128 * E_b) (by positivity) φn ψn A ln xn tn hψn hτn hAE hA_W0
  intro ε hε
  -- Choose s > 0 small so (1/6) * 24300 * (2/3) * s^3 * (6 * E_b) = 16200 * E_b * s^3 < ε / 3
  set s : ℝ := (ε / (60000 * E_b)) ^ (1 / 3 : ℝ)
  have hs_pos : 0 < s := by positivity
  have hs3 : s ^ 3 = ε / (60000 * E_b) := by
    dsimp only [s]
    rw [← Real.rpow_natCast ((ε / (60000 * E_b)) ^ (1 / 3 : ℝ)), ← Real.rpow_mul (by positivity)]
    norm_num
  set K_cr : ℝ := 4050 * (1 + s⁻¹ ^ 6 / 6)
  have hKcr_pos : 0 < K_cr := by positivity
  rw [Metric.tendsto_atTop] at hkin_lim hL6_lim
  obtain ⟨N_k, hN_k⟩ := hkin_lim (ε / 3) (by positivity)
  obtain ⟨N_6, hN_6⟩ := hL6_lim (ε / (3 * K_cr)) (by positivity)
  refine ⟨max N_k N_6, fun n hn => ?_⟩
  have hk := hN_k n (le_trans (le_max_left _ _) hn)
  have h6 := hN_6 n (le_trans (le_max_right _ _) hn)
  rw [Real.dist_eq, sub_zero] at hk h6
  have hkin_le : -(4 * Real.pi ^ 2 * h1Inner (A n) (ψn n)) ≤ ε / 3 := by
    have := (abs_le.mp hk.le).1; linarith only [this]
  have hcr_le : K_cr * (∫ y : R3, (‖(ψn n : R3 → ℂ) y‖ ^ 5 * ‖(A n : R3 → ℂ) y‖ +
      ‖(ψn n : R3 → ℂ) y‖ * ‖(A n : R3 → ℂ) y‖ ^ 5)) ≤ ε / 3 := by
    have h1 := le_trans (le_abs_self _) h6.le
    have hm := mul_le_mul_of_nonneg_left h1 hKcr_pos.le
    have heq : K_cr * (ε / (3 * K_cr)) = ε / 3 := by field_simp [hKcr_pos.ne']
    linarith only [hm, heq]
  have hr6_le : ∫ y : R3, ‖(rn n : R3 → ℂ) y‖ ^ 6 ≤ 6 * E_b := by
    have hE := energy_eq_h1_plus_L6 (rn n)
    have hkn : 0 ≤ 2 * Real.pi ^ 2 * h1NormSq (rn n) := mul_nonneg (by positivity) (h1NormSq_nonneg (rn n))
    have := hrnE n; linarith only [hE, hkn, this]
  -- Expand energies in Ḣ^1 + L^6 form
  have hc1 : ((rn n : R3 → ℂ) + ((∑ j : Fin J, ψ j n : SchwartzMap R3 ℂ) : R3 → ℂ)) = ((rn n + A n : SchwartzMap R3 ℂ) : R3 → ℂ) := rfl
  have hc2 : ((ψn n : R3 → ℂ) + (rn n : R3 → ℂ) + ((∑ j : Fin J, ψ j n : SchwartzMap R3 ℂ) : R3 → ℂ)) =
      ((ψn n + rn n + A n : SchwartzMap R3 ℂ) : R3 → ℂ) := rfl
  have hc3 : ((ψn n : R3 → ℂ) + (rn n : R3 → ℂ)) = ((ψn n + rn n : SchwartzMap R3 ℂ) : R3 → ℂ) := rfl
  rw [hc1, hc2, hc3, energy_eq_h1_plus_L6 (rn n + A n), energy_eq_h1_plus_L6 (ψn n + rn n + A n),
    energy_eq_h1_plus_L6 (rn n), energy_eq_h1_plus_L6 (ψn n + rn n)]
  -- Kinetic identity: (h1(rn+A) - h1(ψn+rn+A)) - (h1(rn) - h1(ψn+rn)) = -2 * h1Inner (A n) (ψn n)
  have hkin_id : (h1NormSq (rn n + A n) - h1NormSq (ψn n + rn n + A n)) -
      (h1NormSq (rn n) - h1NormSq (ψn n + rn n)) = -(2 * h1Inner (A n) (ψn n)) := by
    have hassoc : ψn n + rn n + A n = ψn n + (rn n + A n) := add_assoc _ _ _
    rw [hassoc, h1NormSq_add (ψn n) (rn n + A n), h1NormSq_add (ψn n) (rn n),
      h1Inner_symm (ψn n) (rn n + A n), h1Inner_add_left (rn n) (A n) (ψn n), h1Inner_symm (ψn n) (rn n)]
    ring
  -- L^6 difference bound
  have hL6_diff : ((∫ y : R3, ‖((rn n + A n : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 6) -
        (∫ y : R3, ‖((ψn n + rn n + A n : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 6)) -
      ((∫ y : R3, ‖(rn n : R3 → ℂ) y‖ ^ 6) -
        (∫ y : R3, ‖((ψn n + rn n : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 6)) ≤
      6 * (K_cr * (∫ y : R3, (‖(ψn n : R3 → ℂ) y‖ ^ 5 * ‖(A n : R3 → ℂ) y‖ +
        ‖(ψn n : R3 → ℂ) y‖ * ‖(A n : R3 → ℂ) y‖ ^ 5)) + 2700 * s ^ 3 * (∫ y : R3, ‖(rn n : R3 → ℂ) y‖ ^ 6)) := by
    have hi1 : Integrable (fun y : R3 => ‖((rn n + A n : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 6) volume :=
      ((rn n + A n).memLp 6 volume).integrable_norm_pow (by norm_num)
    have hi2 : Integrable (fun y : R3 => ‖((ψn n + rn n + A n : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 6) volume :=
      ((ψn n + rn n + A n).memLp 6 volume).integrable_norm_pow (by norm_num)
    have hi3 : Integrable (fun y : R3 => ‖(rn n : R3 → ℂ) y‖ ^ 6) volume :=
      ((rn n).memLp 6 volume).integrable_norm_pow (by norm_num)
    have hi4 : Integrable (fun y : R3 => ‖((ψn n + rn n : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 6) volume :=
      ((ψn n + rn n).memLp 6 volume).integrable_norm_pow (by norm_num)
    have hcr_int : Integrable (fun y : R3 => ‖(ψn n : R3 → ℂ) y‖ ^ 5 * ‖(A n : R3 → ℂ) y‖ +
        ‖(ψn n : R3 → ℂ) y‖ * ‖(A n : R3 → ℂ) y‖ ^ 5) volume := by
      have hψ6 : Integrable (fun y : R3 => ‖(ψn n : R3 → ℂ) y‖ ^ 6) volume := ((ψn n).memLp 6 volume).integrable_norm_pow (by norm_num)
      have hA6 : Integrable (fun y : R3 => ‖(A n : R3 → ℂ) y‖ ^ 6) volume := ((A n).memLp 6 volume).integrable_norm_pow (by norm_num)
      refine ((hψ6.add hA6).const_mul 2).mono'
        ((((ψn n).continuous.norm.pow 5).mul (A n).continuous.norm).add
          ((ψn n).continuous.norm.mul ((A n).continuous.norm.pow 5))).aestronglyMeasurable
        (of_forall fun y => by
          rw [Real.norm_of_nonneg (by positivity)]
          have h1 := amgm_pow6_51 (norm_nonneg ((ψn n : R3 → ℂ) y)) (norm_nonneg ((A n : R3 → ℂ) y)) one_pos
          have h2 := amgm_pow6_51 (norm_nonneg ((A n : R3 → ℂ) y)) (norm_nonneg ((ψn n : R3 → ℂ) y)) one_pos
          simp only [inv_one, one_pow, mul_one] at h1 h2; dsimp only [Pi.add_apply]
          have hnn1 : 0 ≤ ‖(ψn n : R3 → ℂ) y‖ ^ 6 := by positivity
          have hnn2 : 0 ≤ ‖(A n : R3 → ℂ) y‖ ^ 6 := by positivity
          linarith only [h1, h2, hnn1, hnn2])
    have h12 : Integrable (fun y : R3 => ‖((rn n + A n : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 6 -
        ‖((ψn n + rn n + A n : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 6) volume := hi1.sub hi2
    have h34 : Integrable (fun y : R3 => ‖(rn n : R3 → ℂ) y‖ ^ 6 -
        ‖((ψn n + rn n : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 6) volume := hi3.sub hi4
    rw [← integral_sub hi1 hi2, ← integral_sub hi3 hi4, ← integral_sub h12 h34]
    have hrhs_i : Integrable (fun y : R3 =>
        (6 * K_cr) * (‖(ψn n : R3 → ℂ) y‖ ^ 5 * ‖(A n : R3 → ℂ) y‖ + ‖(ψn n : R3 → ℂ) y‖ * ‖(A n : R3 → ℂ) y‖ ^ 5) +
        (6 * (2700 * s ^ 3)) * ‖(rn n : R3 → ℂ) y‖ ^ 6) volume :=
      (hcr_int.const_mul _).add (hi3.const_mul _)
    have hmono := integral_mono (h12.sub h34) hrhs_i fun y => by
      dsimp only [Pi.sub_apply]
      change (‖(rn n : R3 → ℂ) y + (A n : R3 → ℂ) y‖ ^ 6 - ‖(ψn n : R3 → ℂ) y + (rn n : R3 → ℂ) y + (A n : R3 → ℂ) y‖ ^ 6) -
        (‖(rn n : R3 → ℂ) y‖ ^ 6 - ‖(ψn n : R3 → ℂ) y + (rn n : R3 → ℂ) y‖ ^ 6) ≤ _
      have h1 := (le_abs_self _).trans (norm_three_pow6_diff_le ((ψn n : R3 → ℂ) y) ((rn n : R3 → ℂ) y) ((A n : R3 → ℂ) y) hs_pos)
      dsimp only [K_cr]; linarith only [h1]
    rw [integral_add (hcr_int.const_mul _) (hi3.const_mul _), integral_const_mul, integral_const_mul] at hmono
    dsimp only [Pi.sub_apply] at hmono
    linarith only [hmono]
  have hr6_term : 2700 * s ^ 3 * (∫ y : R3, ‖(rn n : R3 → ℂ) y‖ ^ 6) ≤ ε / 3 := by
    have hm := mul_le_mul_of_nonneg_left hr6_le (by positivity : 0 ≤ 2700 * s ^ 3)
    have heq : 2700 * s ^ 3 * (6 * E_b) = 27 / 100 * ε := by
      rw [hs3]; field_simp [hEb.ne']; ring
    linarith only [hm, heq, hε]
  have hkin_pi : (2 * Real.pi ^ 2 * h1NormSq (rn n + A n) - 2 * Real.pi ^ 2 * h1NormSq (ψn n + rn n + A n)) -
      (2 * Real.pi ^ 2 * h1NormSq (rn n) - 2 * Real.pi ^ 2 * h1NormSq (ψn n + rn n)) ≤ ε / 3 := by
    have heq : (2 * Real.pi ^ 2 * h1NormSq (rn n + A n) - 2 * Real.pi ^ 2 * h1NormSq (ψn n + rn n + A n)) -
        (2 * Real.pi ^ 2 * h1NormSq (rn n) - 2 * Real.pi ^ 2 * h1NormSq (ψn n + rn n)) =
        2 * Real.pi ^ 2 * ((h1NormSq (rn n + A n) - h1NormSq (ψn n + rn n + A n)) -
          (h1NormSq (rn n) - h1NormSq (ψn n + rn n))) := by ring
    rw [heq, hkin_id]
    linarith only [hkin_le]
  linarith only [hkin_pi, hL6_diff, hcr_le, hr6_term, hε]

end KeraaniH2Proof

end NLSCriticalKeraaniH2Proof

theorem OMA.solution : OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
  refine ⟨?_, ?_⟩
  · intro E_b η hEb hη g ψ φ lam lam' x x' τ τ' hgE hψ hφ_lb hlam' hW_rem hW_g
    exact NLSCriticalKeraaniH2Proof.keraani_h2_conj1 E_b η hEb hη g ψ φ lam lam' x x' τ τ'
      hgE hψ hφ_lb hlam' hW_rem hW_g
  · intro J E_b hEb φn ln xn tn ψn rn φ l x t ψ hψn hτn hψ horth hrnE hprnE hallE
    exact NLSCriticalKeraaniH2Proof.keraani_h2_conj2_v2 J E_b hEb φn ln xn tn ψn rn φ l x t ψ
      hψn hτn hψ horth hrnE hprnE hallE
