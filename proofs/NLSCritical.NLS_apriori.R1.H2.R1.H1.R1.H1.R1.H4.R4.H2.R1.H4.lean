import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1_H1_R1_H4_R4_H2_R1

/-!
# Proof of `NLSCritical.NLS_apriori.R1.H2.R1.H1.R1.H1.R1.H4.R4.H2.R1.H2`

Asymptotically orthogonal nonlinear profile assembly into an approximate solution of the 3D
energy-critical defocusing nonlinear Schrodinger equation (`SubcritR4_H2.R1.H2`).
Credit: @ssydyc2
-/
open MeasureTheory Filter Set Real Complex
open scoped Topology ENNReal NNReal
open Filter.Eventually (of_forall)
open EuclideanSpace (single)
open Function (uncurry)
open ENNReal (ofReal_rpow_of_nonneg ofReal_ne_top ofReal_le_ofReal ofReal_toReal ofReal_pos ofReal_le_ofReal_iff ofReal_lt_ofReal_iff ofReal_lt_top toReal_ofReal toReal_nonneg toReal_pos toReal_mul toReal_pow toReal_rpow lintegral_mul_le_Lp_mul_Lq mul_rpow_of_nonneg zero_rpow_of_pos top_rpow_of_pos)

namespace NLSCriticalSubcritR4H2H2Proof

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



-- ============================================================================
-- Section: Elementary Inequalities, Scaling, and Orthogonal Profile Assembly
-- ============================================================================

open scoped Laplacian ContDiff

lemma young_weighted {a b c p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (hpq : p.HolderConjugate q) :
    a * b ≤ (c ^ p / p) * a ^ p + (c⁻¹ ^ q / q) * b ^ q := by
  have h1 := Real.young_inequality_of_nonneg (mul_nonneg hc.le ha) (mul_nonneg (inv_pos.mpr hc).le hb) hpq
  have hmul : (c * a) * (c⁻¹ * b) = a * b := by field_simp [hc.ne']
  rw [hmul, Real.mul_rpow hc.le ha, Real.mul_rpow (inv_pos.mpr hc).le hb] at h1
  have hr1 : c ^ p * a ^ p / p = (c ^ p / p) * a ^ p := by ring
  have hr2 : c⁻¹ ^ q * b ^ q / q = (c⁻¹ ^ q / q) * b ^ q := by ring
  linarith only [h1, hr1, hr2]

lemma finset_sum_rpow_le {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i)
    {p : ℝ} (hp : 1 ≤ p) :
    (∑ i ∈ s, f i) ^ p ≤ (s.card : ℝ) ^ (p - 1) * ∑ i ∈ s, (f i) ^ p := by
  rcases eq_or_ne s.card 0 with h0 | hne
  · rw [Finset.card_eq_zero.mp h0]; simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, mul_zero]
    rw [Real.zero_rpow (by linarith)]
  have hcard : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ p) := convexOn_rpow hp
  have hle := hconv.map_sum_le (t := s) (w := fun _ => (s.card : ℝ)⁻¹) (p := f)
    (fun _ _ => inv_nonneg.mpr hcard.le)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne'])
    (fun i hi => hf i hi)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hle
  rw [Real.mul_rpow (inv_nonneg.mpr hcard.le) (Finset.sum_nonneg hf)] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hcard.le p)
  rw [← mul_assoc, ← Real.mul_rpow hcard.le (inv_nonneg.mpr hcard.le),
    mul_inv_cancel₀ hcard.ne', Real.one_rpow, one_mul] at hmul
  have hpow : (s.card : ℝ) ^ p * (s.card : ℝ)⁻¹ = (s.card : ℝ) ^ (p - 1) := by
    rw [Real.rpow_sub hcard, Real.rpow_one, div_eq_mul_inv]
  rwa [← mul_assoc, hpow] at hmul

lemma finset_sum_pow_le {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i)
    {m : ℕ} (hm : 1 ≤ m) :
    (∑ i ∈ s, f i) ^ m ≤ (s.card : ℝ) ^ (m - 1) * ∑ i ∈ s, (f i) ^ m := by
  have h := finset_sum_rpow_le s hf (p := (m : ℝ)) (by exact_mod_cast hm)
  have hsub : ((m : ℝ) - 1) = ((m - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hm, Nat.cast_one]
  rw [hsub, Real.rpow_natCast, Real.rpow_natCast] at h
  simpa only [Real.rpow_natCast] using h

lemma norm_add_pow6_weighted (a b : ℂ) :
    ‖a + b‖ ^ 6 ≤ (5 / 4 : ℝ) * ‖a‖ ^ 6 + 10 ^ 9 * ‖b‖ ^ 6 := by
  have htri : ‖a + b‖ ^ 6 ≤ (‖a‖ + ‖b‖) ^ 6 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 6
  rcases le_total ‖b‖ (‖a‖ / 30) with hle | hge
  · have h1 : ‖a‖ + ‖b‖ ≤ (31 / 30 : ℝ) * ‖a‖ := by linarith
    have h2 : (‖a‖ + ‖b‖) ^ 6 ≤ ((31 / 30 : ℝ) * ‖a‖) ^ 6 := pow_le_pow_left₀ (by positivity) h1 6
    rw [mul_pow] at h2
    have h3 : (31 / 30 : ℝ) ^ 6 ≤ 5 / 4 := by norm_num
    have h4 := mul_le_mul_of_nonneg_right h3 (pow_nonneg (norm_nonneg a) 6)
    linarith only [htri, h2, h4, show (0 : ℝ) ≤ (10 : ℝ) ^ 9 * ‖b‖ ^ 6 by positivity]
  · have h1 : ‖a‖ + ‖b‖ ≤ 31 * ‖b‖ := by linarith
    have h2 : (‖a‖ + ‖b‖) ^ 6 ≤ (31 * ‖b‖) ^ 6 := pow_le_pow_left₀ (by positivity) h1 6
    rw [mul_pow] at h2
    have h3 : (31 : ℝ) ^ 6 ≤ 10 ^ 9 := by norm_num
    have h4 := mul_le_mul_of_nonneg_right h3 (pow_nonneg (norm_nonneg b) 6)
    linarith only [htri, h2, h4, show (0 : ℝ) ≤ (5 / 4 : ℝ) * ‖a‖ ^ 6 by positivity]

lemma energy_nonneg_schwartz (f : SchwartzMap R3 ℂ) : 0 ≤ NLSCritical.energy (f : R3 → ℂ) :=
  integral_nonneg fun _ => add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)

lemma energy_add_weighted (f g : SchwartzMap R3 ℂ) :
    NLSCritical.energy ((f + g : SchwartzMap R3 ℂ) : R3 → ℂ) ≤
      (5 / 4 : ℝ) * NLSCritical.energy (f : R3 → ℂ) + 10 ^ 9 * NLSCritical.energy (g : R3 → ℂ) := by
  have h1 := energy_eq_h1_plus_L6 (f + g)
  have hf := energy_eq_h1_plus_L6 f
  have hg := energy_eq_h1_plus_L6 g
  have hkin : h1NormSq (f + g) ≤ (5 / 4 : ℝ) * h1NormSq f + 5 * h1NormSq g := by
    have hadd := h1NormSq_add f g
    have habs := h1Inner_abs_le f g
    have hle : h1Inner f g ≤ Real.sqrt (h1NormSq f) * Real.sqrt (h1NormSq g) := (abs_le.mp habs).2
    have hnf : 0 ≤ h1NormSq f := h1NormSq_nonneg f
    have hng : 0 ≤ h1NormSq g := h1NormSq_nonneg g
    have hsq := sq_nonneg (Real.sqrt (h1NormSq f) / 2 - 2 * Real.sqrt (h1NormSq g))
    have hsf : Real.sqrt (h1NormSq f) ^ 2 = h1NormSq f := Real.sq_sqrt hnf
    have hsg : Real.sqrt (h1NormSq g) ^ 2 = h1NormSq g := Real.sq_sqrt hng
    nlinarith only [hadd, hle, hsq, hsf, hsg]
  have hL6 : ∫ y : R3, ‖((f + g : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 6 ≤
      (5 / 4 : ℝ) * (∫ y : R3, ‖(f : R3 → ℂ) y‖ ^ 6) + 10 ^ 9 * (∫ y : R3, ‖(g : R3 → ℂ) y‖ ^ 6) := by
    have hf6 : Integrable (fun y : R3 => ‖(f : R3 → ℂ) y‖ ^ 6) volume :=
      (f.memLp 6 volume).integrable_norm_pow (by norm_num)
    have hg6 : Integrable (fun y : R3 => ‖(g : R3 → ℂ) y‖ ^ 6) volume :=
      (g.memLp 6 volume).integrable_norm_pow (by norm_num)
    have hfg6 : Integrable (fun y : R3 => ‖((f + g : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 6) volume :=
      ((f + g).memLp 6 volume).integrable_norm_pow (by norm_num)
    have hmono := integral_mono hfg6 ((hf6.const_mul (5 / 4 : ℝ)).add (hg6.const_mul (10 ^ 9 : ℝ))) fun y =>
      norm_add_pow6_weighted (f y) (g y)
    dsimp only [Pi.add_apply] at hmono
    rwa [integral_add (hf6.const_mul _) (hg6.const_mul _), integral_const_mul, integral_const_mul] at hmono
  have hng : 0 ≤ h1NormSq g := h1NormSq_nonneg g
  have hpi : (0 : ℝ) < 2 * Real.pi ^ 2 := by positivity
  have h1' : 2 * Real.pi ^ 2 * h1NormSq (f + g) ≤
      (5 / 4 : ℝ) * (2 * Real.pi ^ 2 * h1NormSq f) + 10 ^ 9 * (2 * Real.pi ^ 2 * h1NormSq g) := by
    have hm := mul_le_mul_of_nonneg_left hkin hpi.le
    nlinarith only [hm, hng, hpi]
  linarith only [h1, hf, hg, h1', hL6]

lemma energy_neg_schwartz (f : SchwartzMap R3 ℂ) :
    NLSCritical.energy ((-f : SchwartzMap R3 ℂ) : R3 → ℂ) = NLSCritical.energy (f : R3 → ℂ) := by
  unfold NLSCritical.energy
  refine integral_congr_ae (of_forall fun y => ?_)
  have hfun : ((-f : SchwartzMap R3 ℂ) : R3 → ℂ) = -(f : R3 → ℂ) := rfl
  rw [hfun]
  have hfd : fderiv ℝ (-(f : R3 → ℂ)) y = -fderiv ℝ (f : R3 → ℂ) y := fderiv_neg
  simp only [Pi.neg_apply, hfd, ContinuousLinearMap.neg_apply, norm_neg]

lemma schwartz_sum_apply {ι : Type*} (s : Finset ι) (d : ι → SchwartzMap R3 ℂ) (y : R3) :
    ((∑ j ∈ s, d j : SchwartzMap R3 ℂ) : R3 → ℂ) y = ∑ j ∈ s, (d j : R3 → ℂ) y := by
  classical
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s has ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    change (d a : R3 → ℂ) y + ((∑ j ∈ s, d j : SchwartzMap R3 ℂ) : R3 → ℂ) y = _
    rw [ih]

lemma fourier_schwartz_sum {ι : Type*} (s : Finset ι) (d : ι → SchwartzMap R3 ℂ) (ξ : R3) :
    FourierTransform.fourier ((∑ j ∈ s, d j : SchwartzMap R3 ℂ) : R3 → ℂ) ξ =
      ∑ j ∈ s, FourierTransform.fourier (d j : R3 → ℂ) ξ := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; exact fourier_schwartz_zero ξ
  | cons a s has ih => rw [Finset.sum_cons, Finset.sum_cons, fourier_schwartz_add, ih]

lemma energy_sum_le {J : ℕ} (d : Fin J → SchwartzMap R3 ℂ) :
    NLSCritical.energy ((∑ j : Fin J, d j : SchwartzMap R3 ℂ) : R3 → ℂ) ≤
      ((J : ℝ) ^ 5 + 1) * ∑ j : Fin J, NLSCritical.energy (d j : R3 → ℂ) := by
  rcases eq_or_ne J 0 with rfl | hJne
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    unfold NLSCritical.energy
    have h0 : ((0 : SchwartzMap R3 ℂ) : R3 → ℂ) = fun _ => 0 := rfl
    rw [h0]; simp [fderiv_const]
  have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hJne
  have hkin : h1NormSq (∑ j : Fin J, d j) ≤ (J : ℝ) * ∑ j : Fin J, h1NormSq (d j) := by
    unfold h1NormSq
    have hint_j : ∀ j : Fin J, Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (d j : R3 → ℂ) ξ‖ ^ 2) volume :=
      fun j => freq_kin_integrable (d j)
    have hmono := integral_mono (freq_kin_integrable (∑ j : Fin J, d j))
      ((integrable_finsetSum Finset.univ fun j _ => hint_j j).const_mul (J : ℝ)) fun ξ => by
      rw [fourier_schwartz_sum]
      have htri := norm_sum_le Finset.univ (fun j : Fin J => FourierTransform.fourier (d j : R3 → ℂ) ξ)
      have hsq : ‖∑ j : Fin J, FourierTransform.fourier (d j : R3 → ℂ) ξ‖ ^ 2 ≤
          (J : ℝ) * ∑ j : Fin J, ‖FourierTransform.fourier (d j : R3 → ℂ) ξ‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        have h2 := finset_sum_pow_le Finset.univ (f := fun j => ‖FourierTransform.fourier (d j : R3 → ℂ) ξ‖)
          (fun _ _ => norm_nonneg _) (m := 2) (by norm_num)
        simp only [Finset.card_univ, Fintype.card_fin, Nat.reduceSub, pow_one] at h2
        exact h1.trans h2
      have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg ‖ξ‖)
      rw [← mul_assoc, mul_comm (‖ξ‖ ^ 2) (J : ℝ), mul_assoc, Finset.mul_sum] at hmul
      exact hmul
    rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ => hint_j j] at hmono
    exact hmono
  have hL6 : ∫ y : R3, ‖((∑ j : Fin J, d j : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 6 ≤
      (J : ℝ) ^ 5 * ∑ j : Fin J, ∫ y : R3, ‖(d j : R3 → ℂ) y‖ ^ 6 := by
    have hint_j : ∀ j : Fin J, Integrable (fun y : R3 => ‖(d j : R3 → ℂ) y‖ ^ 6) volume :=
      fun j => ((d j).memLp 6 volume).integrable_norm_pow (by norm_num)
    have hint_s : Integrable (fun y : R3 => ‖((∑ j : Fin J, d j : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 6) volume :=
      ((∑ j : Fin J, d j).memLp 6 volume).integrable_norm_pow (by norm_num)
    have hmono := integral_mono hint_s ((integrable_finsetSum Finset.univ fun j _ => hint_j j).const_mul ((J : ℝ) ^ 5)) fun y => by
      rw [schwartz_sum_apply]
      have htri := norm_sum_le Finset.univ (fun j : Fin J => (d j : R3 → ℂ) y)
      have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 6
      have h2 := finset_sum_pow_le Finset.univ (f := fun j : Fin J => ‖(d j : R3 → ℂ) y‖)
        (fun _ _ => norm_nonneg _) (m := 6) (by norm_num)
      simp only [Finset.card_univ, Fintype.card_fin, Nat.reduceSub] at h2
      exact h1.trans h2
    rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ => hint_j j] at hmono
    exact hmono
  rw [energy_eq_h1_plus_L6]
  have hsum_E : ∑ j : Fin J, NLSCritical.energy (d j : R3 → ℂ) =
      2 * Real.pi ^ 2 * (∑ j : Fin J, h1NormSq (d j)) +
      (1 / 6 : ℝ) * (∑ j : Fin J, ∫ y : R3, ‖(d j : R3 → ℂ) y‖ ^ 6) := by
    simp_rw [energy_eq_h1_plus_L6, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum_E]
  have hJ_le : (J : ℝ) ≤ (J : ℝ) ^ 5 + 1 := by
    have h1 : (J : ℝ) ≤ (J : ℝ) ^ 5 := le_self_pow₀ hJ1 (by norm_num)
    linarith
  have hkin_nn : 0 ≤ 2 * Real.pi ^ 2 * (∑ j : Fin J, h1NormSq (d j)) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => h1NormSq_nonneg (d j))
  have hL6_nn : 0 ≤ (1 / 6 : ℝ) * (∑ j : Fin J, ∫ y : R3, ‖(d j : R3 → ℂ) y‖ ^ 6) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => integral_nonneg fun _ => by positivity)
  have hA : 2 * Real.pi ^ 2 * h1NormSq (∑ j : Fin J, d j) ≤
      ((J : ℝ) ^ 5 + 1) * (2 * Real.pi ^ 2 * (∑ j : Fin J, h1NormSq (d j))) := by
    calc 2 * Real.pi ^ 2 * h1NormSq (∑ j : Fin J, d j)
        ≤ 2 * Real.pi ^ 2 * ((J : ℝ) * ∑ j : Fin J, h1NormSq (d j)) := mul_le_mul_of_nonneg_left hkin (by positivity)
      _ = (J : ℝ) * (2 * Real.pi ^ 2 * ∑ j : Fin J, h1NormSq (d j)) := by ring
      _ ≤ ((J : ℝ) ^ 5 + 1) * (2 * Real.pi ^ 2 * ∑ j : Fin J, h1NormSq (d j)) := mul_le_mul_of_nonneg_right hJ_le hkin_nn
  have hB : (1 / 6 : ℝ) * (∫ y : R3, ‖((∑ j : Fin J, d j : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 6) ≤
      ((J : ℝ) ^ 5 + 1) * ((1 / 6 : ℝ) * ∑ j : Fin J, ∫ y : R3, ‖(d j : R3 → ℂ) y‖ ^ 6) := by
    calc (1 / 6 : ℝ) * (∫ y : R3, ‖((∑ j : Fin J, d j : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 6)
        ≤ (1 / 6 : ℝ) * ((J : ℝ) ^ 5 * ∑ j : Fin J, ∫ y : R3, ‖(d j : R3 → ℂ) y‖ ^ 6) := mul_le_mul_of_nonneg_left hL6 (by positivity)
      _ = (J : ℝ) ^ 5 * ((1 / 6 : ℝ) * ∑ j : Fin J, ∫ y : R3, ‖(d j : R3 → ℂ) y‖ ^ 6) := by ring
      _ ≤ ((J : ℝ) ^ 5 + 1) * ((1 / 6 : ℝ) * ∑ j : Fin J, ∫ y : R3, ‖(d j : R3 → ℂ) y‖ ^ 6) :=
          mul_le_mul_of_nonneg_right (by linarith) hL6_nn
  linarith only [hA, hB]

-- ============================================================================
-- Section: Ufree Scaling, Linearity, Integrability, and Energy Scaling
-- ============================================================================

lemma Ufree_rescale_translate (d : SchwartzMap R3 ℂ) {lam : ℝ} (hlam : 0 < lam) (x : R3) (t : ℝ) (y : R3) :
    Ufree t (fun z => ((Real.sqrt lam : ℝ) : ℂ) * d (lam • (z - x))) y =
      ((Real.sqrt lam : ℝ) : ℂ) * Ufree (lam ^ 2 * t) (d : R3 → ℂ) (lam • (y - x)) := by
  obtain ⟨d_sc, hd_sc⟩ := schwartz_rescale_translate d hlam x
  have hd_eq : (fun z => ((Real.sqrt lam : ℝ) : ℂ) * d (lam • (z - x))) = (d_sc : R3 → ℂ) :=
    funext fun z => (hd_sc z).symm
  rw [hd_eq]; unfold Ufree; rw [Real.fourierInv_eq, Real.fourierInv_eq]
  have hpt : ∀ ξ : R3,
      Real.fourierChar (inner ℝ ξ y) • (Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
        FourierTransform.fourier (d_sc : R3 → ℂ) ξ) =
      (((Real.sqrt lam * lam⁻¹ ^ 3 : ℝ) : ℂ)) *
        (Real.fourierChar (inner ℝ (lam⁻¹ • ξ) (lam • (y - x))) •
          (Complex.exp ((-(4 * Real.pi ^ 2 * (lam ^ 2 * t) * ‖lam⁻¹ • ξ‖ ^ 2) : ℝ) * Complex.I) *
            FourierTransform.fourier (d : R3 → ℂ) (lam⁻¹ • ξ))) := fun ξ => by
    rw [fourier_rescale_translate d d_sc hlam x hd_sc ξ]
    have hin : inner ℝ (lam⁻¹ • ξ) (lam • (y - x)) = inner ℝ ξ y - inner ℝ x ξ := by
      rw [inner_smul_left, inner_smul_right]; simp only [conj_trivial]
      rw [← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul, inner_sub_right, real_inner_comm ξ x]
    have hfc : (Real.fourierChar (inner ℝ ξ y) : ℂ) * (Real.fourierChar (-inner ℝ x ξ) : ℂ) =
        (Real.fourierChar (inner ℝ (lam⁻¹ • ξ) (lam • (y - x))) : ℂ) := by
      rw [hin, sub_eq_add_neg, AddChar.map_add_eq_mul, Circle.coe_mul]
    have hsm : (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) =
        -(4 * Real.pi ^ 2 * (lam ^ 2 * t) * ‖lam⁻¹ • ξ‖ ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam), mul_pow]
      field_simp [hlam.ne']
    rw [hsm]
    simp only [Circle.smul_def, smul_eq_mul]
    rw [← hfc]; ring
  simp_rw [hpt, integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure R3))
    (f := fun ζ : R3 => Real.fourierChar (inner ℝ ζ (lam • (y - x))) •
      (Complex.exp ((-(4 * Real.pi ^ 2 * (lam ^ 2 * t) * ‖ζ‖ ^ 2) : ℝ) * Complex.I) *
        FourierTransform.fourier (d : R3 → ℂ) ζ))
    lam⁻¹ (hR := (inv_pos.mpr hlam).le), finrank_R3_lp, inv_pow, inv_inv, Complex.real_smul]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv]
  have hlc : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hcoef_c : (↑(Real.sqrt lam) * ((↑lam : ℂ) ^ 3)⁻¹) * (↑lam ^ 3) = ↑(Real.sqrt lam) := by field_simp [hlc]
  rw [← mul_assoc, hcoef_c]

lemma Ufree_L10_rescale_translate_eq (d : SchwartzMap R3 ℂ) {lam : ℝ} (hlam : 0 < lam) (x : R3) :
    ∫ t : ℝ, ∫ y : R3, ‖Ufree t (fun z => ((Real.sqrt lam : ℝ) : ℂ) * d (lam • (z - x))) y‖ ^ 10 =
      ∫ s : ℝ, ∫ z : R3, ‖Ufree s (d : R3 → ℂ) z‖ ^ 10 := by
  have hinner : ∀ t : ℝ,
      ∫ y : R3, ‖Ufree t (fun z => ((Real.sqrt lam : ℝ) : ℂ) * d (lam • (z - x))) y‖ ^ 10 =
        lam ^ 2 * ∫ z : R3, ‖Ufree (lam ^ 2 * t) (d : R3 → ℂ) z‖ ^ 10 := fun t => by
    have hpt : (fun y : R3 => ‖Ufree t (fun z => ((Real.sqrt lam : ℝ) : ℂ) * d (lam • (z - x))) y‖ ^ 10) =
        fun y => lam ^ 5 * ‖Ufree (lam ^ 2 * t) (d : R3 → ℂ) (lam • (y - x))‖ ^ 10 := by
      ext y
      rw [Ufree_rescale_translate d hlam x t y, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.sqrt_pos.mpr hlam), mul_pow]
      have hsq : Real.sqrt lam ^ 10 = lam ^ 5 := by
        calc Real.sqrt lam ^ 10 = (Real.sqrt lam ^ 2) ^ 5 := by ring
          _ = lam ^ 5 := by rw [Real.sq_sqrt hlam.le]
      rw [hsq]
    rw [hpt, integral_const_mul]
    have hshift := integral_sub_right_eq_self (μ := (volume : Measure R3))
      (fun y : R3 => ‖Ufree (lam ^ 2 * t) (d : R3 → ℂ) (lam • y)‖ ^ 10) x
    rw [hshift, Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure R3))
      (f := fun z : R3 => ‖Ufree (lam ^ 2 * t) (d : R3 → ℂ) z‖ ^ 10)
      lam (hR := hlam.le), finrank_R3_lp, smul_eq_mul, ← mul_assoc]
    have hpow : lam ^ 5 * (lam ^ 3)⁻¹ = lam ^ 2 := by field_simp [hlam.ne']
    rw [hpow]
  simp_rw [hinner]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun s : ℝ => ∫ z : R3, ‖Ufree s (d : R3 → ℂ) z‖ ^ 10) (lam ^ 2),
    smul_eq_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hlam)), ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero 2 hlam.ne'), one_mul]

lemma Ufree_eq_ae_schrodFun (d : SchwartzMap R3 ℂ) (t : ℝ) :
    (fun y : R3 => Ufree t (d : R3 → ℂ) y) =ᵐ[volume] schrodFun t (d : R3 → ℂ) := by
  symm
  rw [schrodFun_of_memLp _ (d.memLp 2 volume)]
  let g : R3 → ℂ := fun ζ => schrodMult t ζ * FourierTransform.fourier (d : R3 → ℂ) ζ
  have hFd : ∀ ζ, FourierTransform.fourier (d : R3 → ℂ) ζ = (FourierTransform.fourier d : SchwartzMap R3 ℂ) ζ :=
    fun ζ => (congrFun (SchwartzMap.fourier_coe d) ζ).symm
  have hg1 : Integrable g volume := by
    refine (FourierTransform.fourier d).integrable.norm.mono'
      (by dsimp only [g]; simp_rw [hFd]; exact ((continuous_schrodMult _).mul (FourierTransform.fourier d).continuous).aestronglyMeasurable)
      (of_forall fun ζ => by dsimp only [g]; rw [norm_mul, norm_schrodMult, one_mul, hFd])
  have hg2 : MemLp g 2 volume := by
    refine ((FourierTransform.fourier d).memLp 2 volume).norm.mono'
      (by dsimp only [g]; simp_rw [hFd]; exact ((continuous_schrodMult _).mul (FourierTransform.fourier d).continuous).aestronglyMeasurable)
      (of_forall fun ζ => by dsimp only [g]; rw [norm_mul, norm_schrodMult, one_mul, hFd])
  have hlp : schrodL2 t ((d.memLp 2 volume).toLp (d : R3 → ℂ)) = (Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) := by
    unfold schrodL2
    simp only [LinearIsometry.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry]
    refine congrArg (Lp.fourierTransformₗᵢ R3 ℂ).symm ?_
    apply Lp.ext
    filter_upwards [schrodMultL2_coeFn t (Lp.fourierTransformₗᵢ R3 ℂ ((d.memLp 2 volume).toLp (d : R3 → ℂ))),
      fourierL2_eq_ae_fourier d.integrable (d.memLp 2 volume), hg2.coeFn_toLp] with ζ h1 h2 h3
    change ((schrodMultL2 t) ((Lp.fourierTransformₗᵢ R3 ℂ) ((d.memLp 2 volume).toLp (d : R3 → ℂ))) : R3 → ℂ) ζ = _
    rw [h1, h2, h3]
  rw [hlp]
  filter_upwards [fourierInvL2_eq_ae_fourierInv hg1 hg2] with z hz
  rw [hz]; rfl

lemma Ufree_continuous_joint (d : SchwartzMap R3 ℂ) :
    Continuous (fun p : ℝ × R3 => Ufree p.1 (d : R3 → ℂ) p.2) := by
  have hFd : ∀ ζ, FourierTransform.fourier (d : R3 → ℂ) ζ = (FourierTransform.fourier d : SchwartzMap R3 ℂ) ζ :=
    fun ζ => (congrFun (SchwartzMap.fourier_coe d) ζ).symm
  have heq : (fun p : ℝ × R3 => Ufree p.1 (d : R3 → ℂ) p.2) =
      fun p => ∫ ξ : R3, (Real.fourierChar (inner ℝ ξ p.2) : ℂ) *
        (schrodMult p.1 ξ * (FourierTransform.fourier d : SchwartzMap R3 ℂ) ξ) := by
    ext p; unfold Ufree; rw [Real.fourierInv_eq]
    refine integral_congr_ae (of_forall fun ξ => ?_)
    dsimp only; rw [Circle.smul_def, smul_eq_mul, hFd]; rfl
  rw [heq]
  refine continuous_of_dominated (bound := fun ξ : R3 => ‖(FourierTransform.fourier d : SchwartzMap R3 ℂ) ξ‖) ?_ ?_
    (FourierTransform.fourier d).integrable.norm ?_
  · intro p
    have hc : Continuous (fun ξ : R3 => (Real.fourierChar (inner ℝ ξ p.2) : ℂ) *
        (schrodMult p.1 ξ * (FourierTransform.fourier d : SchwartzMap R3 ℂ) ξ)) := by
      have h1 : Continuous (fun ξ : R3 => (Real.fourierChar (inner ℝ ξ p.2) : ℂ)) := by
        have h : (fun ξ : R3 => (Real.fourierChar (inner ℝ ξ p.2) : ℂ)) =
            fun ξ => Complex.exp (((2 * Real.pi * inner ℝ ξ p.2 : ℝ) : ℂ) * Complex.I) := by
          ext ξ; rw [Real.fourierChar_apply]
        rw [h]
        exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul ((innerSL ℝ).flip p.2).continuous)).mul continuous_const)
      exact h1.mul ((continuous_schrodMult p.1).mul (FourierTransform.fourier d).continuous)
    exact hc.aestronglyMeasurable
  · intro p; refine of_forall fun ξ => ?_
    rw [norm_mul, norm_fourierChar_coe, one_mul, norm_mul, norm_schrodMult, one_mul]
  · refine of_forall fun ξ => ?_
    have h1 : Continuous (fun p : ℝ × R3 => (Real.fourierChar (inner ℝ ξ p.2) : ℂ)) := by
      have h : (fun p : ℝ × R3 => (Real.fourierChar (inner ℝ ξ p.2) : ℂ)) =
          fun p => Complex.exp (((2 * Real.pi * inner ℝ ξ p.2 : ℝ) : ℂ) * Complex.I) := by
        ext p; rw [Real.fourierChar_apply]
      rw [h]
      exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul ((innerSL ℝ ξ).continuous.comp continuous_snd))).mul continuous_const)
    have h2 : Continuous (fun p : ℝ × R3 => schrodMult p.1 ξ) := by
      unfold schrodMult
      exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ((continuous_const.mul continuous_fst).mul continuous_const).neg).mul continuous_const)
    exact h1.mul (h2.mul continuous_const)

lemma Ufree_L10_spatial_integrable (d : SchwartzMap R3 ℂ) (t : ℝ) :
    Integrable (fun y : R3 => ‖Ufree t (d : R3 → ℂ) y‖ ^ 10) volume := by
  have hFd : ∀ ζ, FourierTransform.fourier (d : R3 → ℂ) ζ = (FourierTransform.fourier d : SchwartzMap R3 ℂ) ζ :=
    fun ζ => (congrFun (SchwartzMap.fourier_coe d) ζ).symm
  set C₁ : ℝ := ∫ ξ : R3, ‖(FourierTransform.fourier d : SchwartzMap R3 ℂ) ξ‖
  have hC₁_nn : 0 ≤ C₁ := integral_nonneg fun _ => norm_nonneg _
  have hlinf : ∀ y : R3, ‖Ufree t (d : R3 → ℂ) y‖ ≤ C₁ := fun y => by
    unfold Ufree; rw [Real.fourierInv_eq]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono ?_ (FourierTransform.fourier d).integrable.norm fun ξ => ?_
    · refine (FourierTransform.fourier d).integrable.norm.congr (of_forall fun ξ => ?_)
      dsimp only; rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul, norm_mul,
        show Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) = schrodMult t ξ from rfl,
        norm_schrodMult, one_mul, hFd]
    · rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul, norm_mul,
        show Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) = schrodMult t ξ from rfl,
        norm_schrodMult, one_mul, hFd]
  have h2_int : Integrable (fun y : R3 => ‖Ufree t (d : R3 → ℂ) y‖ ^ 2) volume := by
    have hs2 : Integrable (fun y : R3 => ‖schrodFun t (d : R3 → ℂ) y‖ ^ 2) volume := by
      rw [schrodFun_of_memLp _ (d.memLp 2 volume)]; exact (Lp.memLp _).norm.integrable_sq
    refine hs2.congr ?_
    filter_upwards [Ufree_eq_ae_schrodFun d t] with y hy
    rw [hy]
  refine (h2_int.const_mul (C₁ ^ 8)).mono'
    ((((Ufree_continuous_joint d).comp (continuous_const.prodMk continuous_id)).norm.pow 10).aestronglyMeasurable)
    (of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h8 : ‖Ufree t (d : R3 → ℂ) y‖ ^ 8 ≤ C₁ ^ 8 := pow_le_pow_left₀ (norm_nonneg _) (hlinf y) 8
  have hm := mul_le_mul_of_nonneg_right h8 (sq_nonneg ‖Ufree t (d : R3 → ℂ) y‖)
  linarith only [hm, show ‖Ufree t (d : R3 → ℂ) y‖ ^ 10 = ‖Ufree t (d : R3 → ℂ) y‖ ^ 8 * ‖Ufree t (d : R3 → ℂ) y‖ ^ 2 by ring]

lemma Ufree_L10_time_integrable (d : SchwartzMap R3 ℂ) :
    Integrable (fun t : ℝ => ∫ y : R3, ‖Ufree t (d : R3 → ℂ) y‖ ^ 10) volume := by
  have hFd : ∀ ζ, FourierTransform.fourier (d : R3 → ℂ) ζ = (FourierTransform.fourier d : SchwartzMap R3 ℂ) ζ :=
    fun ζ => (congrFun (SchwartzMap.fourier_coe d) ζ).symm
  set C₁ : ℝ := ∫ ξ : R3, ‖(FourierTransform.fourier d : SchwartzMap R3 ℂ) ξ‖
  set L1 : ℝ := ∫ y : R3, ‖(d : R3 → ℂ) y‖
  set L2 : ℝ := ∫ y : R3, ‖(d : R3 → ℂ) y‖ ^ 2
  have hC₁_nn : 0 ≤ C₁ := integral_nonneg fun _ => norm_nonneg _
  have hL1_nn : 0 ≤ L1 := integral_nonneg fun _ => norm_nonneg _
  have hL2_nn : 0 ≤ L2 := integral_nonneg fun _ => sq_nonneg _
  have hmeas : AEStronglyMeasurable (fun t : ℝ => ∫ y : R3, ‖Ufree t (d : R3 → ℂ) y‖ ^ 10) volume :=
    ((((Ufree_continuous_joint d).norm.pow 10).aestronglyMeasurable).integral_prod_right')
  have h2_val : ∀ t : ℝ, ∫ y : R3, ‖Ufree t (d : R3 → ℂ) y‖ ^ 2 = L2 := fun t => by
    have h2s : Integrable (fun y : R3 => ‖schrodFun t (d : R3 → ℂ) y‖ ^ 2) volume := by
      rw [schrodFun_of_memLp _ (d.memLp 2 volume)]; exact (Lp.memLp _).norm.integrable_sq
    have hcongr : ∫ y : R3, ‖Ufree t (d : R3 → ℂ) y‖ ^ 2 = ∫ y : R3, ‖schrodFun t (d : R3 → ℂ) y‖ ^ 2 :=
      integral_congr_ae (by filter_upwards [Ufree_eq_ae_schrodFun d t] with y hy; rw [hy])
    rw [hcongr, integral_eq_lintegral_of_nonneg_ae (of_forall fun _ => sq_nonneg _) h2s.aestronglyMeasurable,
      schrodFun_L2_isometry t (d.memLp 2 volume),
      ← integral_eq_lintegral_of_nonneg_ae (of_forall fun _ => sq_nonneg _) ((d.memLp 2 volume).norm.integrable_sq).aestronglyMeasurable]
  have hbd_all : ∀ t : ℝ, ∫ y : R3, ‖Ufree t (d : R3 → ℂ) y‖ ^ 10 ≤ C₁ ^ 8 * L2 := fun t => by
    have h2_int : Integrable (fun y : R3 => ‖Ufree t (d : R3 → ℂ) y‖ ^ 2) volume := by
      have hs2 : Integrable (fun y : R3 => ‖schrodFun t (d : R3 → ℂ) y‖ ^ 2) volume := by
        rw [schrodFun_of_memLp _ (d.memLp 2 volume)]; exact (Lp.memLp _).norm.integrable_sq
      exact hs2.congr (by filter_upwards [Ufree_eq_ae_schrodFun d t] with y hy; rw [hy])
    have hlinf : ∀ y : R3, ‖Ufree t (d : R3 → ℂ) y‖ ≤ C₁ := fun y => by
      unfold Ufree; rw [Real.fourierInv_eq]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine integral_mono ?_ (FourierTransform.fourier d).integrable.norm fun ξ => ?_
      · refine (FourierTransform.fourier d).integrable.norm.congr (of_forall fun ξ => ?_)
        dsimp only; rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul, norm_mul,
          show Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) = schrodMult t ξ from rfl,
          norm_schrodMult, one_mul, hFd]
      · rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul, norm_mul,
          show Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) = schrodMult t ξ from rfl,
          norm_schrodMult, one_mul, hFd]
    have hmono := integral_mono (Ufree_L10_spatial_integrable d t) (h2_int.const_mul (C₁ ^ 8)) fun y => by
      have h8 := pow_le_pow_left₀ (norm_nonneg _) (hlinf y) 8
      have hm := mul_le_mul_of_nonneg_right h8 (sq_nonneg ‖Ufree t (d : R3 → ℂ) y‖)
      linarith only [hm, show ‖Ufree t (d : R3 → ℂ) y‖ ^ 10 = ‖Ufree t (d : R3 → ℂ) y‖ ^ 8 * ‖Ufree t (d : R3 → ℂ) y‖ ^ 2 by ring]
    rwa [integral_const_mul, h2_val t] at hmono
  have hbd_far : ∀ t : ℝ, 1 ≤ |t| → ∫ y : R3, ‖Ufree t (d : R3 → ℂ) y‖ ^ 10 ≤ L1 ^ 8 * L2 / (1 + t ^ 2) := fun t ht => by
    have ht_ne : t ≠ 0 := by intro h0; subst h0; norm_num at ht
    have hdisp := schrodFun_dispersive_L1_Linf ht_ne d.integrable (d.memLp 2 volume)
    set B : ℝ := (4 * Real.pi * |t|) ^ (-(3 / 2 : ℝ)) * L1
    have hB_nn : 0 ≤ B := by positivity
    have h2_int : Integrable (fun y : R3 => ‖Ufree t (d : R3 → ℂ) y‖ ^ 2) volume := by
      have hs2 : Integrable (fun y : R3 => ‖schrodFun t (d : R3 → ℂ) y‖ ^ 2) volume := by
        rw [schrodFun_of_memLp _ (d.memLp 2 volume)]; exact (Lp.memLp _).norm.integrable_sq
      exact hs2.congr (by filter_upwards [Ufree_eq_ae_schrodFun d t] with y hy; rw [hy])
    have hmono := integral_mono_ae (Ufree_L10_spatial_integrable d t) (h2_int.const_mul (B ^ 8)) (by
      filter_upwards [Ufree_eq_ae_schrodFun d t, hdisp] with y hy hz
      rw [hy]
      have h8 := pow_le_pow_left₀ (norm_nonneg _) hz 8
      have hm := mul_le_mul_of_nonneg_right h8 (sq_nonneg ‖schrodFun t (d : R3 → ℂ) y‖)
      linarith only [hm, show ‖schrodFun t (d : R3 → ℂ) y‖ ^ 10 = ‖schrodFun t (d : R3 → ℂ) y‖ ^ 8 * ‖schrodFun t (d : R3 → ℂ) y‖ ^ 2 by ring])
    rw [integral_const_mul, h2_val t] at hmono
    refine hmono.trans ?_
    have hB8 : B ^ 8 = (4 * Real.pi * |t|) ^ (-(12 : ℝ)) * L1 ^ 8 := by
      dsimp only [B]; rw [mul_pow, ← Real.rpow_natCast ((4 * Real.pi * |t|) ^ (-(3 / 2 : ℝ))),
        ← Real.rpow_mul (by positivity)]; norm_num
    rw [hB8, mul_assoc]
    have h4pi : (4 * Real.pi * |t|) ^ (-(12 : ℝ)) ≤ (1 + t ^ 2)⁻¹ := by
      rw [Real.rpow_neg (by positivity), show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      refine inv_anti₀ (by positivity) ?_
      have ht2 : 1 ≤ t ^ 2 := by nlinarith [sq_abs t]
      have h1 : 1 + t ^ 2 ≤ 2 * t ^ 2 := by linarith
      have h2 : 2 * t ^ 2 ≤ (4 * Real.pi * |t|) ^ 2 := by
        have hp : 3 < Real.pi := Real.pi_gt_three
        have : (4 * Real.pi * |t|) ^ 2 = 16 * Real.pi ^ 2 * t ^ 2 := by rw [mul_pow, mul_pow, sq_abs]; ring
        rw [this]; have hp2 : 9 < Real.pi ^ 2 := by nlinarith [hp]
        nlinarith [sq_nonneg t, hp2]
      have h3 : (1 : ℝ) ≤ 4 * Real.pi * |t| := by nlinarith [Real.pi_gt_three]
      have h4 : (4 * Real.pi * |t|) ^ 2 ≤ (4 * Real.pi * |t|) ^ 12 := pow_le_pow_right₀ h3 (by norm_num)
      linarith only [h1, h2, h4]
    have hm := mul_le_mul_of_nonneg_right h4pi (mul_nonneg (pow_nonneg hL1_nn 8) hL2_nn)
    rw [inv_mul_eq_div] at hm
    exact hm
  -- Dominated by K / (1 + t^2) which is integrable on ℝ!
  set K : ℝ := 2 * C₁ ^ 8 * L2 + L1 ^ 8 * L2 + 1
  have hK_pos : 0 < K := by positivity
  have hdom : Integrable (fun t : ℝ => K * (1 + t ^ 2)⁻¹) volume :=
    integrable_inv_one_add_sq.const_mul K
  refine hdom.mono' hmeas (of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => by positivity)]
  by_cases ht : 1 ≤ |t|
  · have h1 := hbd_far t ht
    rw [div_eq_mul_inv] at h1
    have h2 : L1 ^ 8 * L2 ≤ K := by dsimp only [K]; linarith [show (0 : ℝ) ≤ 2 * C₁ ^ 8 * L2 by positivity]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  · push Not at ht
    have h1 := hbd_all t
    have h2 : 1 + t ^ 2 ≤ 2 := by nlinarith [abs_lt.mp ht]
    have h3 : (2 : ℝ)⁻¹ ≤ (1 + t ^ 2)⁻¹ := inv_anti₀ (by positivity) h2
    have h4 : C₁ ^ 8 * L2 = (2 * C₁ ^ 8 * L2) * 2⁻¹ := by ring
    have h5 : (2 * C₁ ^ 8 * L2) * 2⁻¹ ≤ K * (1 + t ^ 2)⁻¹ :=
      mul_le_mul (by dsimp only [K]; linarith [show (0 : ℝ) ≤ L1 ^ 8 * L2 by positivity]) h3 (by positivity) hK_pos.le
    linarith only [h1, h4, h5]

lemma Ufree_schwartz_add (f g : SchwartzMap R3 ℂ) (t : ℝ) (y : R3) :
    Ufree t ((f + g : SchwartzMap R3 ℂ) : R3 → ℂ) y = Ufree t (f : R3 → ℂ) y + Ufree t (g : R3 → ℂ) y := by
  unfold Ufree; rw [Real.fourierInv_eq, Real.fourierInv_eq, Real.fourierInv_eq]
  have hint : ∀ h : SchwartzMap R3 ℂ,
      Integrable (fun ξ : R3 => Real.fourierChar (inner ℝ ξ y) •
        (Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * FourierTransform.fourier (h : R3 → ℂ) ξ)) volume := fun h => by
    have hF : ∀ ξ, FourierTransform.fourier (h : R3 → ℂ) ξ = (FourierTransform.fourier h : SchwartzMap R3 ℂ) ξ :=
      fun ξ => (congrFun (SchwartzMap.fourier_coe h) ξ).symm
    refine (FourierTransform.fourier h).integrable.norm.mono' ?_ (of_forall fun ξ => ?_)
    · have h1 : Continuous (fun ξ : R3 => (Real.fourierChar (inner ℝ ξ y) : ℂ)) := by
        have heq : (fun ξ : R3 => (Real.fourierChar (inner ℝ ξ y) : ℂ)) =
            fun ξ => Complex.exp (((2 * Real.pi * inner ℝ ξ y : ℝ) : ℂ) * Complex.I) := by
          ext ξ; rw [Real.fourierChar_apply]
        rw [heq]
        exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul ((innerSL ℝ).flip y).continuous)).mul continuous_const)
      have hc : Continuous (fun ξ : R3 => Real.fourierChar (inner ℝ ξ y) •
          (Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * FourierTransform.fourier (h : R3 → ℂ) ξ)) := by
        simp_rw [Circle.smul_def, smul_eq_mul, hF]
        exact h1.mul ((continuous_schrodMult t).mul (FourierTransform.fourier h).continuous)
      exact hc.aestronglyMeasurable
    · rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul, norm_mul,
        show Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) = schrodMult t ξ from rfl,
        norm_schrodMult, one_mul, hF]
  have hpt : ∀ ξ : R3,
      Real.fourierChar (inner ℝ ξ y) • (Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
        FourierTransform.fourier ((f + g : SchwartzMap R3 ℂ) : R3 → ℂ) ξ) =
      Real.fourierChar (inner ℝ ξ y) • (Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
        FourierTransform.fourier (f : R3 → ℂ) ξ) +
      Real.fourierChar (inner ℝ ξ y) • (Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
        FourierTransform.fourier (g : R3 → ℂ) ξ) := fun ξ => by
    rw [fourier_schwartz_add f g ξ, mul_add, smul_add]
  simp_rw [hpt]
  exact integral_add (hint f) (hint g)

lemma Ufree_schwartz_zero (t : ℝ) (y : R3) : Ufree t ((0 : SchwartzMap R3 ℂ) : R3 → ℂ) y = 0 := by
  unfold Ufree; rw [Real.fourierInv_eq]
  simp_rw [fourier_schwartz_zero, mul_zero, smul_zero, integral_zero]

lemma Ufree_schwartz_sum {ι : Type*} (s : Finset ι) (d : ι → SchwartzMap R3 ℂ) (t : ℝ) (y : R3) :
    Ufree t ((∑ i ∈ s, d i : SchwartzMap R3 ℂ) : R3 → ℂ) y = ∑ i ∈ s, Ufree t (d i : R3 → ℂ) y := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; exact Ufree_schwartz_zero t y
  | cons a s has ih => rw [Finset.sum_cons, Finset.sum_cons, Ufree_schwartz_add, ih]

lemma Ufree_schwartz_sub (f g : SchwartzMap R3 ℂ) (t : ℝ) (y : R3) :
    Ufree t ((f - g : SchwartzMap R3 ℂ) : R3 → ℂ) y = Ufree t (f : R3 → ℂ) y - Ufree t (g : R3 → ℂ) y := by
  have h := Ufree_schwartz_add (f - g) g t y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma Ufree_L10_sum_le {J : ℕ} (d : Fin J → SchwartzMap R3 ℂ) :
    ∫ t : ℝ, ∫ y : R3, ‖Ufree t ((∑ j : Fin J, d j : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 10 ≤
      (J : ℝ) ^ 9 * ∑ j : Fin J, ∫ t : ℝ, ∫ y : R3, ‖Ufree t (d j : R3 → ℂ) y‖ ^ 10 := by
  rcases eq_or_ne J 0 with rfl | hJne
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    have h0 : ∀ t y, ‖Ufree t ((0 : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 10 = 0 := fun t y => by
      rw [Ufree_schwartz_zero, norm_zero, zero_pow (by norm_num)]
    simp_rw [h0, integral_zero]; exact le_rfl
  have hmono_t : ∀ t : ℝ,
      ∫ y : R3, ‖Ufree t ((∑ j : Fin J, d j : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 10 ≤
        (J : ℝ) ^ 9 * ∑ j : Fin J, ∫ y : R3, ‖Ufree t (d j : R3 → ℂ) y‖ ^ 10 := fun t => by
    have hint_j : ∀ j : Fin J, Integrable (fun y : R3 => ‖Ufree t (d j : R3 → ℂ) y‖ ^ 10) volume :=
      fun j => Ufree_L10_spatial_integrable (d j) t
    have hmono := integral_mono (Ufree_L10_spatial_integrable (∑ j : Fin J, d j) t)
      ((integrable_finsetSum Finset.univ fun j _ => hint_j j).const_mul ((J : ℝ) ^ 9)) fun y => by
      rw [Ufree_schwartz_sum]
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ fun j => Ufree t (d j : R3 → ℂ) y) 10
      have h2 := finset_sum_pow_le Finset.univ (f := fun j => ‖Ufree t (d j : R3 → ℂ) y‖)
        (fun _ _ => norm_nonneg _) (m := 10) (by norm_num)
      simp only [Finset.card_univ, Fintype.card_fin, Nat.reduceSub] at h2
      exact h1.trans h2
    rwa [integral_const_mul, integral_finsetSum Finset.univ fun j _ => hint_j j] at hmono
  have hint_t : ∀ j : Fin J, Integrable (fun t : ℝ => ∫ y : R3, ‖Ufree t (d j : R3 → ℂ) y‖ ^ 10) volume :=
    fun j => Ufree_L10_time_integrable (d j)
  have hmono := integral_mono (Ufree_L10_time_integrable (∑ j : Fin J, d j))
    ((integrable_finsetSum Finset.univ fun j _ => hint_t j).const_mul ((J : ℝ) ^ 9)) hmono_t
  rwa [integral_const_mul, integral_finsetSum Finset.univ fun j _ => hint_t j] at hmono

lemma energy_rescale_translate_eq (φ φ_sc : SchwartzMap R3 ℂ) {lam : ℝ} (hlam : 0 < lam) (x : R3)
    (hφ_sc : ∀ y, (φ_sc : R3 → ℂ) y = ((Real.sqrt lam : ℝ) : ℂ) * φ (lam • (y - x))) :
    NLSCritical.energy (φ_sc : R3 → ℂ) = NLSCritical.energy (φ : R3 → ℂ) := by
  have hfd_sc : ∀ (y : R3) (j : Fin 3), ‖fderiv ℝ (φ_sc : R3 → ℂ) y (single j 1)‖ ^ 2 =
      lam ^ 3 * ‖fderiv ℝ (φ : R3 → ℂ) (lam • (y - x)) (single j 1)‖ ^ 2 := fun y j => by
    have hfun : (φ_sc : R3 → ℂ) = fun z => ((Real.sqrt lam : ℝ) : ℂ) * φ (lam • (z - x)) := funext hφ_sc
    have haff : HasFDerivAt (fun z : R3 => lam • (z - x)) (lam • ContinuousLinearMap.id ℝ R3) y := by
      have h1 : (fun z : R3 => lam • (z - x)) = fun z => (lam • ContinuousLinearMap.id ℝ R3) z + -(lam • x) := by
        ext z; simp [sub_eq_add_neg]
      rw [h1]; exact (lam • ContinuousLinearMap.id ℝ R3).hasFDerivAt.add_const _
    have hcomp : HasFDerivAt (φ_sc : R3 → ℂ)
        (((Real.sqrt lam : ℝ) : ℂ) • ((fderiv ℝ (φ : R3 → ℂ) (lam • (y - x))).comp (lam • ContinuousLinearMap.id ℝ R3))) y := by
      rw [hfun]
      exact (((φ.smooth'.differentiable (by simp)) (lam • (y - x))).hasFDerivAt.comp y haff).const_mul _
    rw [hcomp.fderiv]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hlam),
      abs_of_pos hlam, mul_pow]
    have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
    rw [hsq]; ring
  have hnorm6 : ∀ y : R3, ‖(φ_sc : R3 → ℂ) y‖ ^ 6 = lam ^ 3 * ‖(φ : R3 → ℂ) (lam • (y - x))‖ ^ 6 := fun y => by
    rw [hφ_sc y, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hlam), mul_pow]
    have hsq : Real.sqrt lam ^ 6 = lam ^ 3 := by
      calc Real.sqrt lam ^ 6 = (Real.sqrt lam ^ 2) ^ 3 := by ring
        _ = lam ^ 3 := by rw [Real.sq_sqrt hlam.le]
    rw [hsq]
  unfold NLSCritical.energy
  have hpt : (fun y : R3 => (1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (φ_sc : R3 → ℂ) y (single j 1)‖ ^ 2) +
      (1 / 6 : ℝ) * ‖(φ_sc : R3 → ℂ) y‖ ^ 6) =
      fun y => lam ^ 3 * ((1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (φ : R3 → ℂ) (lam • (y - x)) (single j 1)‖ ^ 2) +
        (1 / 6 : ℝ) * ‖(φ : R3 → ℂ) (lam • (y - x))‖ ^ 6) := by
    ext y; simp_rw [hfd_sc y, hnorm6 y, ← Finset.mul_sum]; ring
  rw [hpt, integral_const_mul]
  let g : R3 → ℝ := fun z => (1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (φ : R3 → ℂ) z (single j 1)‖ ^ 2) +
    (1 / 6 : ℝ) * ‖(φ : R3 → ℂ) z‖ ^ 6
  have hshift := integral_sub_right_eq_self (μ := (volume : Measure R3)) (fun y : R3 => g (lam • y)) x
  change lam ^ 3 * ∫ y : R3, g (lam • (y - x)) = ∫ z : R3, g z
  rw [hshift, Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure R3)) (f := g) lam (hR := hlam.le),
    finrank_R3_lp, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hlam.ne'), one_mul]

-- ============================================================================
-- Section: Pairwise Orthogonal Linear-Profile Energy Decoupling
-- ============================================================================

set_option maxHeartbeats 800000 in
lemma L6_orth_spatial_tendsto_zero (φ₁ φ₂ : SchwartzMap R3 ℂ)
    (la₁ la₂ : ℕ → ℝ) (x₁ x₂ : ℕ → R3)
    (hla₁ : ∀ n, 0 < la₁ n) (hla₂ : ∀ n, 0 < la₂ n)
    (horth : ∀ M : ℝ, ∃ N, ∀ n ≥ N, M ≤ la₁ n / la₂ n + la₂ n / la₁ n +
      Real.sqrt (la₁ n * la₂ n) * ‖x₁ n - x₂ n‖) :
    Tendsto (fun n => ∫ y : R3,
      ‖((Real.sqrt (la₁ n) : ℝ) : ℂ) * φ₁ (la₁ n • (y - x₁ n))‖ ^ 5 *
      ‖((Real.sqrt (la₂ n) : ℝ) : ℂ) * φ₂ (la₂ n • (y - x₂ n))‖) atTop (𝓝 0) := by
  have hφ₁_6 : Integrable (fun z : R3 => ‖(φ₁ : R3 → ℂ) z‖ ^ 6) volume :=
    (φ₁.memLp 6 volume).integrable_norm_pow (by norm_num)
  have hφ₂_6 : Integrable (fun z : R3 => ‖(φ₂ : R3 → ℂ) z‖ ^ 6) volume :=
    (φ₂.memLp 6 volume).integrable_norm_pow (by norm_num)
  set I1 : ℝ := ∫ z : R3, ‖(φ₁ : R3 → ℂ) z‖ ^ 6
  set I2 : ℝ := ∫ z : R3, ‖(φ₂ : R3 → ℂ) z‖ ^ 6
  have hI1_nn : 0 ≤ I1 := integral_nonneg fun _ => by positivity
  have hI2_nn : 0 ≤ I2 := integral_nonneg fun _ => by positivity
  have htail : ∀ (φ : SchwartzMap R3 ℂ) (δ : ℝ), 0 < δ →
      ∃ R : ℝ, 0 < R ∧ ∫ z in (Metric.closedBall (0 : R3) R)ᶜ, ‖(φ : R3 → ℂ) z‖ ^ 6 < δ := by
    intro φ δ hδ
    have h6 : Integrable (fun z : R3 => ‖(φ : R3 → ℂ) z‖ ^ 6) volume :=
      (φ.memLp 6 volume).integrable_norm_pow (by norm_num)
    have hlim : Tendsto (fun m : ℕ => ∫ z : R3, (Metric.closedBall (0 : R3) (m : ℝ))ᶜ.indicator
        (fun z => ‖(φ : R3 → ℂ) z‖ ^ 6) z) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _z : R3, (0 : ℝ) by simp]
      refine tendsto_integral_of_dominated_convergence (fun z => ‖(φ : R3 → ℂ) z‖ ^ 6) ?_ h6 ?_ ?_
      · intro m; exact (h6.aestronglyMeasurable.indicator measurableSet_closedBall.compl)
      · intro m; refine of_forall fun z => ?_
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _)]
        exact Set.indicator_le_self' (fun _ _ => by positivity) z
      · refine of_forall fun z => tendsto_atTop_of_eventually_const (i₀ := Nat.ceil ‖z‖ + 1) fun m hm => ?_
        have hmem : z ∈ Metric.closedBall (0 : R3) (m : ℝ) := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact le_trans (Nat.le_ceil ‖z‖) (by exact_mod_cast (by omega : Nat.ceil ‖z‖ ≤ m))
        exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem) _
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨m₀, hm₀⟩ := hlim δ hδ
    refine ⟨(max m₀ 1 : ℕ), by positivity, ?_⟩
    have hm := hm₀ (max m₀ 1) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => Set.indicator_nonneg (fun _ _ => by positivity) _),
      integral_indicator measurableSet_closedBall.compl] at hm
    exact hm
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Choose c1, c2 for tail Young bounds
  set c1 : ℝ := (ε / (10 * (I2 + 1))) ^ (1 / 6 : ℝ)
  have hc1_pos : 0 < c1 := by positivity
  have hc1_6 : c1 ^ 6 / 6 * (I2 + 1) ≤ ε / 60 := by
    dsimp only [c1]; rw [← Real.rpow_natCast ((ε / (10 * (I2 + 1))) ^ (1 / 6 : ℝ)),
      ← Real.rpow_mul (by positivity)]; norm_num
    have hne : I2 + 1 ≠ 0 := by linarith
    field_simp [hne]; linarith
  set δ1 : ℝ := ε / (6 * (5 / 6 * c1⁻¹ ^ (6 / 5 : ℝ) + 1))
  have hδ1_pos : 0 < δ1 := by positivity
  set c2 : ℝ := (ε / (10 * (I1 + 1))) ^ (5 / 6 : ℝ)
  have hc2_pos : 0 < c2 := by positivity
  have hc2_65 : c2 ^ (6 / 5 : ℝ) / (6 / 5 : ℝ) * (I1 + 1) ≤ ε / 12 := by
    dsimp only [c2]; rw [← Real.rpow_mul (by positivity)]; norm_num
    have hne : I1 + 1 ≠ 0 := by linarith
    field_simp [hne]; linarith
  set δ2 : ℝ := ε / (6 * (c2⁻¹ ^ 6 / 6 + 1))
  have hδ2_pos : 0 < δ2 := by positivity
  obtain ⟨R1, hR1_pos, hR1_tail⟩ := htail φ₁ δ1 hδ1_pos
  obtain ⟨R2, hR2_pos, hR2_tail⟩ := htail φ₂ δ2 hδ2_pos
  set R : ℝ := max R1 R2
  have hR_pos : 0 < R := lt_of_lt_of_le hR1_pos (le_max_left _ _)
  have hR1_t : ∫ z in (Metric.closedBall (0 : R3) R)ᶜ, ‖(φ₁ : R3 → ℂ) z‖ ^ 6 < δ1 := by
    have hsub : (Metric.closedBall (0 : R3) R)ᶜ ⊆ (Metric.closedBall (0 : R3) R1)ᶜ :=
      Set.compl_subset_compl.mpr (Metric.closedBall_subset_closedBall (le_max_left _ _))
    exact lt_of_le_of_lt (setIntegral_mono_set hφ₁_6.integrableOn (of_forall fun _ => by positivity) hsub.eventuallyLE) hR1_tail
  have hR2_t : ∫ z in (Metric.closedBall (0 : R3) R)ᶜ, ‖(φ₂ : R3 → ℂ) z‖ ^ 6 < δ2 := by
    have hsub : (Metric.closedBall (0 : R3) R)ᶜ ⊆ (Metric.closedBall (0 : R3) R2)ᶜ :=
      Set.compl_subset_compl.mpr (Metric.closedBall_subset_closedBall (le_max_right _ _))
    exact lt_of_le_of_lt (setIntegral_mono_set hφ₂_6.integrableOn (of_forall fun _ => by positivity) hsub.eventuallyLE) hR2_tail
  obtain ⟨M1, hM1⟩ := φ₁.decay' 0 0
  obtain ⟨M2, hM2⟩ := φ₂.decay' 0 0
  have hM1_bd : ∀ z : R3, ‖(φ₁ : R3 → ℂ) z‖ ≤ max M1 1 := fun z => by
    have h := hM1 z; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h; exact h.trans (le_max_left _ _)
  have hM2_bd : ∀ z : R3, ‖(φ₂ : R3 → ℂ) z‖ ≤ max M2 1 := fun z => by
    have h := hM2 z; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h; exact h.trans (le_max_left _ _)
  set K1 : ℝ := max M1 1
  set K2 : ℝ := max M2 1
  set VR : ℝ := (volume (Metric.closedBall (0 : R3) R)).toReal
  have hVR_lt : volume (Metric.closedBall (0 : R3) R) < ⊤ := measure_closedBall_lt_top
  have hVR_nn : 0 ≤ VR := ENNReal.toReal_nonneg
  set P_bd : ℝ := K1 ^ 5 * K2 * (VR + 1)
  have hP_pos : 0 < P_bd := by positivity
  set B : ℝ := max 1 ((4 * P_bd / ε) ^ 2 + 1)
  have hB_ge1 : 1 ≤ B := le_max_left _ _
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos hB_ge1
  set M_orth : ℝ := 2 * B + 2 * Real.sqrt B * (R + 1) + 1
  obtain ⟨N₀, hN₀⟩ := horth M_orth
  refine ⟨N₀, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => by positivity)]
  -- Define rescaled norms f_n and g_n
  let fn : R3 → ℝ := fun y => ‖((Real.sqrt (la₁ n) : ℝ) : ℂ) * φ₁ (la₁ n • (y - x₁ n))‖
  let gn : R3 → ℝ := fun y => ‖((Real.sqrt (la₂ n) : ℝ) : ℂ) * φ₂ (la₂ n • (y - x₂ n))‖
  have hfn_eq : ∀ y, fn y = Real.sqrt (la₁ n) * ‖(φ₁ : R3 → ℂ) (la₁ n • (y - x₁ n))‖ := fun y => by
    dsimp only [fn]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr (hla₁ n))]
  have hgn_eq : ∀ y, gn y = Real.sqrt (la₂ n) * ‖(φ₂ : R3 → ℂ) (la₂ n • (y - x₂ n))‖ := fun y => by
    dsimp only [gn]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr (hla₂ n))]
  -- Split into in/out balls for both factors
  let S1 : Set R3 := {y : R3 | la₁ n • (y - x₁ n) ∈ Metric.closedBall (0 : R3) R}
  let S2 : Set R3 := {y : R3 | la₂ n • (y - x₂ n) ∈ Metric.closedBall (0 : R3) R}
  have hS1_m : MeasurableSet S1 := measurableSet_closedBall.preimage
    (((continuous_id.sub continuous_const).const_smul (la₁ n)).measurable)
  have hS2_m : MeasurableSet S2 := measurableSet_closedBall.preimage
    (((continuous_id.sub continuous_const).const_smul (la₂ n)).measurable)
  obtain ⟨φ₁_sc, hφ₁_sc⟩ := schwartz_rescale_translate φ₁ (hla₁ n) (x₁ n)
  obtain ⟨φ₂_sc, hφ₂_sc⟩ := schwartz_rescale_translate φ₂ (hla₂ n) (x₂ n)
  have hfn6_int : Integrable (fun y : R3 => fn y ^ 6) volume := by
    have h := (φ₁_sc.memLp 6 volume).integrable_norm_pow (by norm_num)
    exact h.congr (of_forall fun y => by simp only [fn, hφ₁_sc y])
  have hgn6_int : Integrable (fun y : R3 => gn y ^ 6) volume := by
    have h := (φ₂_sc.memLp 6 volume).integrable_norm_pow (by norm_num)
    exact h.congr (of_forall fun y => by simp only [gn, hφ₂_sc y])
  have hprod_int : Integrable (fun y : R3 => fn y ^ 5 * gn y) volume := by
    refine ((hfn6_int.const_mul (5 / 6 : ℝ)).add (hgn6_int.const_mul (1 / 6 : ℝ))).mono'
      ((φ₁_sc.continuous.norm.pow 5 |>.mul φ₂_sc.continuous.norm).aestronglyMeasurable.congr
        (of_forall fun y => by simp only [Pi.mul_apply, Pi.pow_apply, fn, gn, hφ₁_sc y, hφ₂_sc y]))
      (of_forall fun y => by
        rw [Real.norm_of_nonneg (by positivity)]
        have hy := young_weighted (pow_nonneg (show 0 ≤ fn y from norm_nonneg _) 5) (show 0 ≤ gn y from norm_nonneg _) one_pos
          (show ((6 / 5 : ℝ)).HolderConjugate 6 by rw [Real.holderConjugate_iff]; norm_num)
        have h5 : (fn y ^ 5) ^ (6 / 5 : ℝ) = fn y ^ 6 := by
          rw [← Real.rpow_natCast (fn y) 5, ← Real.rpow_mul (show 0 ≤ fn y from norm_nonneg _)]; norm_num
        have h6 : gn y ^ (6 : ℝ) = gn y ^ 6 := Real.rpow_ofNat _ 6
        rw [h5, h6, Real.one_rpow, inv_one, Real.one_rpow] at hy
        simp only [Pi.add_apply]
        linarith only [hy])
  -- Change-of-variable helper for ∫_{S} fn^6 and ∫_{S} gn^6
  have hfn6_val : ∫ y : R3, fn y ^ 6 = I1 := by
    have hpt : (fun y : R3 => fn y ^ 6) = fun y => la₁ n ^ 3 * ‖(φ₁ : R3 → ℂ) (la₁ n • (y - x₁ n))‖ ^ 6 := by
      ext y; rw [hfn_eq y, mul_pow]
      have hsq : Real.sqrt (la₁ n) ^ 6 = la₁ n ^ 3 := by
        calc Real.sqrt (la₁ n) ^ 6 = (Real.sqrt (la₁ n) ^ 2) ^ 3 := by ring
          _ = la₁ n ^ 3 := by rw [Real.sq_sqrt (hla₁ n).le]
      rw [hsq]
    rw [hpt, integral_const_mul, integral_sub_right_eq_self (fun y : R3 => ‖(φ₁ : R3 → ℂ) (la₁ n • y)‖ ^ 6) (x₁ n),
      Measure.integral_comp_smul_of_nonneg (μ := volume) (f := fun z : R3 => ‖(φ₁ : R3 → ℂ) z‖ ^ 6) (la₁ n) (hR := (hla₁ n).le),
      finrank_R3_lp, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 (hla₁ n).ne'), one_mul]
  have hgn6_val : ∫ y : R3, gn y ^ 6 = I2 := by
    have hpt : (fun y : R3 => gn y ^ 6) = fun y => la₂ n ^ 3 * ‖(φ₂ : R3 → ℂ) (la₂ n • (y - x₂ n))‖ ^ 6 := by
      ext y; rw [hgn_eq y, mul_pow]
      have hsq : Real.sqrt (la₂ n) ^ 6 = la₂ n ^ 3 := by
        calc Real.sqrt (la₂ n) ^ 6 = (Real.sqrt (la₂ n) ^ 2) ^ 3 := by ring
          _ = la₂ n ^ 3 := by rw [Real.sq_sqrt (hla₂ n).le]
      rw [hsq]
    rw [hpt, integral_const_mul, integral_sub_right_eq_self (fun y : R3 => ‖(φ₂ : R3 → ℂ) (la₂ n • y)‖ ^ 6) (x₂ n),
      Measure.integral_comp_smul_of_nonneg (μ := volume) (f := fun z : R3 => ‖(φ₂ : R3 → ℂ) z‖ ^ 6) (la₂ n) (hR := (hla₂ n).le),
      finrank_R3_lp, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 (hla₂ n).ne'), one_mul]
  have hfn6_out : ∫ y : R3, S1ᶜ.indicator (fun y => fn y ^ 6) y < δ1 := by
    have hpt : (fun y : R3 => S1ᶜ.indicator (fun y => fn y ^ 6) y) =
        fun y => la₁ n ^ 3 * (Metric.closedBall (0 : R3) R)ᶜ.indicator (fun z => ‖(φ₁ : R3 → ℂ) z‖ ^ 6) (la₁ n • (y - x₁ n)) := by
      ext y; by_cases hy : y ∈ S1ᶜ
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show la₁ n • (y - x₁ n) ∈ (Metric.closedBall (0 : R3) R)ᶜ from hy),
          hfn_eq y, mul_pow]
        have hsq : Real.sqrt (la₁ n) ^ 6 = la₁ n ^ 3 := by
          calc Real.sqrt (la₁ n) ^ 6 = (Real.sqrt (la₁ n) ^ 2) ^ 3 := by ring
            _ = la₁ n ^ 3 := by rw [Real.sq_sqrt (hla₁ n).le]
        rw [hsq]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (show la₁ n • (y - x₁ n) ∉ (Metric.closedBall (0 : R3) R)ᶜ from hy), mul_zero]
    rw [hpt, integral_const_mul,
      integral_sub_right_eq_self (fun y : R3 => (Metric.closedBall (0 : R3) R)ᶜ.indicator (fun z => ‖(φ₁ : R3 → ℂ) z‖ ^ 6) (la₁ n • y)) (x₁ n),
      Measure.integral_comp_smul_of_nonneg (μ := volume) (f := fun z : R3 => (Metric.closedBall (0 : R3) R)ᶜ.indicator (fun z => ‖(φ₁ : R3 → ℂ) z‖ ^ 6) z)
        (la₁ n) (hR := (hla₁ n).le),
      finrank_R3_lp, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 (hla₁ n).ne'), one_mul,
      integral_indicator measurableSet_closedBall.compl]
    exact hR1_t
  have hgn6_out : ∫ y : R3, S2ᶜ.indicator (fun y => gn y ^ 6) y < δ2 := by
    have hpt : (fun y : R3 => S2ᶜ.indicator (fun y => gn y ^ 6) y) =
        fun y => la₂ n ^ 3 * (Metric.closedBall (0 : R3) R)ᶜ.indicator (fun z => ‖(φ₂ : R3 → ℂ) z‖ ^ 6) (la₂ n • (y - x₂ n)) := by
      ext y; by_cases hy : y ∈ S2ᶜ
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show la₂ n • (y - x₂ n) ∈ (Metric.closedBall (0 : R3) R)ᶜ from hy),
          hgn_eq y, mul_pow]
        have hsq : Real.sqrt (la₂ n) ^ 6 = la₂ n ^ 3 := by
          calc Real.sqrt (la₂ n) ^ 6 = (Real.sqrt (la₂ n) ^ 2) ^ 3 := by ring
            _ = la₂ n ^ 3 := by rw [Real.sq_sqrt (hla₂ n).le]
        rw [hsq]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (show la₂ n • (y - x₂ n) ∉ (Metric.closedBall (0 : R3) R)ᶜ from hy), mul_zero]
    rw [hpt, integral_const_mul,
      integral_sub_right_eq_self (fun y : R3 => (Metric.closedBall (0 : R3) R)ᶜ.indicator (fun z => ‖(φ₂ : R3 → ℂ) z‖ ^ 6) (la₂ n • y)) (x₂ n),
      Measure.integral_comp_smul_of_nonneg (μ := volume) (f := fun z : R3 => (Metric.closedBall (0 : R3) R)ᶜ.indicator (fun z => ‖(φ₂ : R3 → ℂ) z‖ ^ 6) z)
        (la₂ n) (hR := (hla₂ n).le),
      finrank_R3_lp, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 (hla₂ n).ne'), one_mul,
      integral_indicator measurableSet_closedBall.compl]
    exact hR2_t
  -- Pointwise split: fn^5 * gn ≤ (S1∩S2).ind (fn^5 * gn) + S1ᶜ.ind (fn^5 * gn) + S2ᶜ.ind (fn^5 * gn)
  have hsplit : ∫ y : R3, fn y ^ 5 * gn y ≤
      (∫ y : R3, (S1 ∩ S2).indicator (fun y => fn y ^ 5 * gn y) y) +
      (∫ y : R3, S1ᶜ.indicator (fun y => fn y ^ 5 * gn y) y) +
      (∫ y : R3, S2ᶜ.indicator (fun y => fn y ^ 5 * gn y) y) := by
    have h1 := hprod_int.indicator (hS1_m.inter hS2_m)
    have h2 := hprod_int.indicator hS1_m.compl
    have h3 := hprod_int.indicator hS2_m.compl
    have hm := integral_mono hprod_int ((h1.add h2).add h3) fun y => by
      simp only [Pi.add_apply]
      by_cases hy1 : y ∈ S1
      · by_cases hy2 : y ∈ S2
        · rw [Set.indicator_of_mem (show y ∈ S1 ∩ S2 from ⟨hy1, hy2⟩), Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy1),
            Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy2), add_zero, add_zero]
        · rw [Set.indicator_of_notMem (fun h => hy2 h.2), Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy1),
            Set.indicator_of_mem (Set.mem_compl hy2), zero_add, zero_add]
      · rw [Set.indicator_of_notMem (fun h => hy1 h.1), Set.indicator_of_mem (Set.mem_compl hy1), zero_add]
        linarith [Set.indicator_nonneg (s := S2ᶜ) (f := fun y => fn y ^ 5 * gn y) (fun _ _ => by positivity) y]
    have h12 : Integrable (fun y => (S1 ∩ S2).indicator (fun y => fn y ^ 5 * gn y) y + S1ᶜ.indicator (fun y => fn y ^ 5 * gn y) y) volume := h1.add h2
    simp only [Pi.add_apply] at hm
    rwa [integral_add h12 h3, integral_add h1 h2] at hm
  -- Bound the two tail integrals via weighted Young
  have ht1_lt : ∫ y : R3, S1ᶜ.indicator (fun y => fn y ^ 5 * gn y) y < ε / 4 := by
    have hcoef1 : 0 < c1⁻¹ ^ (6 / 5 : ℝ) / (6 / 5 : ℝ) := by positivity
    have hmono := integral_mono (hprod_int.indicator hS1_m.compl)
      (((hfn6_int.indicator hS1_m.compl).const_mul (c1⁻¹ ^ (6 / 5 : ℝ) / (6 / 5 : ℝ))).add
        (hgn6_int.const_mul (c1 ^ 6 / 6))) fun y => by
      simp only [Pi.add_apply]
      by_cases hy : y ∈ S1ᶜ
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
        have hyw := young_weighted (pow_nonneg (show 0 ≤ fn y from norm_nonneg _) 5) (show 0 ≤ gn y from norm_nonneg _) (inv_pos.mpr hc1_pos)
          (show ((6 / 5 : ℝ)).HolderConjugate 6 by rw [Real.holderConjugate_iff]; norm_num)
        have h5 : (fn y ^ 5) ^ (6 / 5 : ℝ) = fn y ^ 6 := by
          rw [← Real.rpow_natCast (fn y) 5, ← Real.rpow_mul (show 0 ≤ fn y from norm_nonneg _)]; norm_num
        have h6 : gn y ^ (6 : ℝ) = gn y ^ 6 := Real.rpow_ofNat _ 6
        rw [h5, h6, inv_inv, Real.rpow_ofNat] at hyw
        exact hyw
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero, zero_add]; positivity
    simp only [Pi.add_apply] at hmono
    rw [integral_add ((hfn6_int.indicator hS1_m.compl).const_mul _) (hgn6_int.const_mul _),
      integral_const_mul, integral_const_mul, hgn6_val] at hmono
    have hA : c1⁻¹ ^ (6 / 5 : ℝ) / (6 / 5 : ℝ) * (∫ y : R3, S1ᶜ.indicator (fun y => fn y ^ 6) y) < ε / 6 := by
      have h1 := mul_lt_mul_of_pos_left hfn6_out hcoef1
      have h2 : c1⁻¹ ^ (6 / 5 : ℝ) / (6 / 5 : ℝ) = 5 / 6 * c1⁻¹ ^ (6 / 5 : ℝ) := by ring
      rw [h2] at h1 ⊢
      have h3 : 5 / 6 * c1⁻¹ ^ (6 / 5 : ℝ) * δ1 ≤ ε / 6 := by
        dsimp only [δ1]
        have hpos : 0 < 5 / 6 * c1⁻¹ ^ (6 / 5 : ℝ) + 1 := by positivity
        have hlt : 5 / 6 * c1⁻¹ ^ (6 / 5 : ℝ) ≤ 5 / 6 * c1⁻¹ ^ (6 / 5 : ℝ) + 1 := by linarith
        have hm := mul_le_mul_of_nonneg_right hlt (by positivity : 0 ≤ ε / (6 * (5 / 6 * c1⁻¹ ^ (6 / 5 : ℝ) + 1)))
        have heq : (5 / 6 * c1⁻¹ ^ (6 / 5 : ℝ) + 1) * (ε / (6 * (5 / 6 * c1⁻¹ ^ (6 / 5 : ℝ) + 1))) = ε / 6 := by
          field_simp [hpos.ne']
        linarith only [hm, heq]
      linarith only [h1, h3]
    have hB : c1 ^ 6 / 6 * I2 ≤ ε / 60 := by
      have hm := mul_le_mul_of_nonneg_left (show I2 ≤ I2 + 1 by linarith) (by positivity : 0 ≤ c1 ^ 6 / 6)
      linarith only [hm, hc1_6]
    linarith only [hmono, hA, hB, hε]
  have ht2_lt : ∫ y : R3, S2ᶜ.indicator (fun y => fn y ^ 5 * gn y) y < ε / 4 := by
    have hcoef2 : 0 < c2⁻¹ ^ 6 / 6 := by positivity
    have hmono := integral_mono (hprod_int.indicator hS2_m.compl)
      ((hfn6_int.const_mul (c2 ^ (6 / 5 : ℝ) / (6 / 5 : ℝ))).add
        ((hgn6_int.indicator hS2_m.compl).const_mul (c2⁻¹ ^ 6 / 6))) fun y => by
      simp only [Pi.add_apply]
      by_cases hy : y ∈ S2ᶜ
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
        have hyw := young_weighted (pow_nonneg (show 0 ≤ fn y from norm_nonneg _) 5) (show 0 ≤ gn y from norm_nonneg _) hc2_pos
          (show ((6 / 5 : ℝ)).HolderConjugate 6 by rw [Real.holderConjugate_iff]; norm_num)
        have h5 : (fn y ^ 5) ^ (6 / 5 : ℝ) = fn y ^ 6 := by
          rw [← Real.rpow_natCast (fn y) 5, ← Real.rpow_mul (show 0 ≤ fn y from norm_nonneg _)]; norm_num
        have h6 : gn y ^ (6 : ℝ) = gn y ^ 6 := Real.rpow_ofNat _ 6
        rw [h5, h6, Real.rpow_ofNat] at hyw
        exact hyw
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero, add_zero]; positivity
    simp only [Pi.add_apply] at hmono
    rw [integral_add (hfn6_int.const_mul _) ((hgn6_int.indicator hS2_m.compl).const_mul _),
      integral_const_mul, integral_const_mul, hfn6_val] at hmono
    have hA : c2 ^ (6 / 5 : ℝ) / (6 / 5 : ℝ) * I1 ≤ ε / 12 := by
      have hm := mul_le_mul_of_nonneg_left (show I1 ≤ I1 + 1 by linarith) (by positivity : 0 ≤ c2 ^ (6 / 5 : ℝ) / (6 / 5 : ℝ))
      linarith only [hm, hc2_65]
    have hB : c2⁻¹ ^ 6 / 6 * (∫ y : R3, S2ᶜ.indicator (fun y => gn y ^ 6) y) < ε / 6 := by
      have h1 := mul_lt_mul_of_pos_left hgn6_out hcoef2
      have h3 : c2⁻¹ ^ 6 / 6 * δ2 ≤ ε / 6 := by
        dsimp only [δ2]
        have hpos : 0 < c2⁻¹ ^ 6 / 6 + 1 := by positivity
        have hm := mul_le_mul_of_nonneg_right (show c2⁻¹ ^ 6 / 6 ≤ c2⁻¹ ^ 6 / 6 + 1 by linarith)
          (by positivity : 0 ≤ ε / (6 * (c2⁻¹ ^ 6 / 6 + 1)))
        have heq : (c2⁻¹ ^ 6 / 6 + 1) * (ε / (6 * (c2⁻¹ ^ 6 / 6 + 1))) = ε / 6 := by field_simp [hpos.ne']
        linarith only [hm, heq]
      linarith only [h1, h3]
    linarith only [hmono, hA, hB, hε]
  -- Bound the core integral on S1 ∩ S2 using 3-case orthogonality
  have hcore_lt : ∫ y : R3, (S1 ∩ S2).indicator (fun y => fn y ^ 5 * gn y) y < ε / 4 := by
    have horth_n := hN₀ n hn
    by_cases h1 : B < la₁ n / la₂ n
    · -- Frame 1: factor is √(la₂/la₁) < B^(-1/2)
      have hle_pt : ∀ y : R3, (S1 ∩ S2).indicator (fun y => fn y ^ 5 * gn y) y ≤
          Real.sqrt (la₂ n / la₁ n) * (K1 ^ 5 * K2) *
            (la₁ n ^ 3 * (Metric.closedBall (0 : R3) R).indicator (fun _ => (1 : ℝ)) (la₁ n • (y - x₁ n))) := fun y => by
        by_cases hy : y ∈ S1 ∩ S2
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show la₁ n • (y - x₁ n) ∈ Metric.closedBall (0 : R3) R from hy.1), hfn_eq y, hgn_eq y, mul_pow]
          have hsq : Real.sqrt (la₁ n) ^ 5 * Real.sqrt (la₂ n) = Real.sqrt (la₂ n / la₁ n) * la₁ n ^ 3 := by
            have hsr1 : Real.sqrt (la₁ n) ≠ 0 := (Real.sqrt_pos.mpr (hla₁ n)).ne'
            have hsq1 : Real.sqrt (la₁ n) ^ 2 = la₁ n := Real.sq_sqrt (hla₁ n).le
            rw [Real.sqrt_div (hla₂ n).le, div_mul_eq_mul_div, eq_div_iff hsr1]
            calc Real.sqrt (la₁ n) ^ 5 * Real.sqrt (la₂ n) * Real.sqrt (la₁ n)
                = Real.sqrt (la₂ n) * (Real.sqrt (la₁ n) ^ 2) ^ 3 := by ring
              _ = Real.sqrt (la₂ n) * la₁ n ^ 3 := by rw [hsq1]
          have hK : ‖(φ₁ : R3 → ℂ) (la₁ n • (y - x₁ n))‖ ^ 5 * ‖(φ₂ : R3 → ℂ) (la₂ n • (y - x₂ n))‖ ≤ K1 ^ 5 * K2 :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hM1_bd _) 5) (hM2_bd _) (norm_nonneg _) (by positivity)
          have hm := mul_le_mul_of_nonneg_left hK (by positivity : 0 ≤ Real.sqrt (la₁ n) ^ 5 * Real.sqrt (la₂ n))
          calc Real.sqrt (la₁ n) ^ 5 * ‖(φ₁ : R3 → ℂ) (la₁ n • (y - x₁ n))‖ ^ 5 *
                (Real.sqrt (la₂ n) * ‖(φ₂ : R3 → ℂ) (la₂ n • (y - x₂ n))‖)
              = (Real.sqrt (la₁ n) ^ 5 * Real.sqrt (la₂ n)) *
                  (‖(φ₁ : R3 → ℂ) (la₁ n • (y - x₁ n))‖ ^ 5 * ‖(φ₂ : R3 → ℂ) (la₂ n • (y - x₂ n))‖) := by ring
            _ ≤ (Real.sqrt (la₁ n) ^ 5 * Real.sqrt (la₂ n)) * (K1 ^ 5 * K2) := hm
            _ = Real.sqrt (la₂ n / la₁ n) * (K1 ^ 5 * K2) * (la₁ n ^ 3 * 1) := by rw [hsq]; ring
        · have h1p := hla₁ n; have h2p := hla₂ n; rw [Set.indicator_of_notMem hy]; exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
            (Set.indicator_nonneg (fun _ _ => by norm_num) _))
      have hint_rhs : Integrable (fun y : R3 => la₁ n ^ 3 * (Metric.closedBall (0 : R3) R).indicator (fun _ => (1 : ℝ)) (la₁ n • (y - x₁ n))) volume := by
        have h1_ball : Integrable ((Metric.closedBall (0 : R3) R).indicator (fun _ : R3 => (1 : ℝ))) volume :=
          (integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const (C := (1 : ℝ)) (hs := hVR_lt.ne))
        have hcomp : Integrable (fun y : R3 => (Metric.closedBall (0 : R3) R).indicator (fun _ : R3 => (1 : ℝ)) (la₁ n • (y - x₁ n))) volume := by
          have hsc := h1_ball.comp_smul (hla₁ n).ne'
          exact hsc.comp_sub_right (x₁ n)
        exact hcomp.const_mul (la₁ n ^ 3)
      have hmono := integral_mono (hprod_int.indicator (hS1_m.inter hS2_m))
        (hint_rhs.const_mul (Real.sqrt (la₂ n / la₁ n) * (K1 ^ 5 * K2))) hle_pt
      rw [integral_const_mul, integral_const_mul,
        integral_sub_right_eq_self (fun y : R3 => (Metric.closedBall (0 : R3) R).indicator (fun _ : R3 => (1 : ℝ)) (la₁ n • y)) (x₁ n),
        Measure.integral_comp_smul_of_nonneg (μ := volume) (f := (Metric.closedBall (0 : R3) R).indicator (fun _ : R3 => (1 : ℝ)))
          (la₁ n) (hR := (hla₁ n).le),
        finrank_R3_lp, smul_eq_mul,
        integral_indicator measurableSet_closedBall, setIntegral_const, Measure.real_def, smul_eq_mul, mul_one] at hmono
      have hsimp1 : Real.sqrt (la₂ n / la₁ n) * (K1 ^ 5 * K2) * (la₁ n ^ 3 * ((la₁ n ^ 3)⁻¹ * VR)) =
          Real.sqrt (la₂ n / la₁ n) * (K1 ^ 5 * K2) * VR := by
        rw [← mul_assoc (la₁ n ^ 3), mul_inv_cancel₀ (pow_ne_zero 3 (hla₁ n).ne'), one_mul]
      rw [hsimp1] at hmono
      refine lt_of_le_of_lt hmono ?_
      have hinv : la₂ n / la₁ n < B⁻¹ := by
        have h := inv_strictAnti₀ hB_pos h1; rwa [inv_div] at h
      have hsr : Real.sqrt (la₂ n / la₁ n) < (Real.sqrt B)⁻¹ := by
        rw [← Real.sqrt_inv]; exact Real.sqrt_lt_sqrt (div_nonneg (hla₂ n).le (hla₁ n).le) hinv
      have hB_big : 4 * P_bd / ε < Real.sqrt B := by
        have hle : (4 * P_bd / ε) ^ 2 + 1 ≤ B := le_max_right _ _
        have hlt : (4 * P_bd / ε) ^ 2 < B := by linarith
        have hsq := Real.sqrt_lt_sqrt (sq_nonneg _) hlt
        rwa [Real.sqrt_sq (by positivity)] at hsq
      have hsr_lt : (Real.sqrt B)⁻¹ < ε / (4 * P_bd) := by
        have h := inv_strictAnti₀ (by positivity : 0 < 4 * P_bd / ε) hB_big
        rwa [inv_div] at h
      have hsr_lt' : Real.sqrt (la₂ n / la₁ n) < ε / (4 * P_bd) := hsr.trans hsr_lt
      have hm1 : Real.sqrt (la₂ n / la₁ n) * (K1 ^ 5 * K2) * VR ≤ Real.sqrt (la₂ n / la₁ n) * P_bd := by
        dsimp only [P_bd]; nlinarith [show 0 ≤ Real.sqrt (la₂ n / la₁ n) * (K1 ^ 5 * K2) by positivity]
      have hm2 : Real.sqrt (la₂ n / la₁ n) * P_bd < ε / 4 := by
        have h := mul_lt_mul_of_pos_right hsr_lt' hP_pos
        -- Clean field_simp:
        have heq : ε / (4 * P_bd) * P_bd = ε / 4 := by field_simp [hP_pos.ne']
        linarith only [h, heq]
      linarith only [hm1, hm2]
    · by_cases h2 : B < la₂ n / la₁ n
      · -- Frame 2: factor is (la₁/la₂)^(5/2) ≤ √(la₁/la₂) < B^(-1/2)
        have hle_pt : ∀ y : R3, (S1 ∩ S2).indicator (fun y => fn y ^ 5 * gn y) y ≤
            Real.sqrt (la₁ n / la₂ n) * (K1 ^ 5 * K2) *
              (la₂ n ^ 3 * (Metric.closedBall (0 : R3) R).indicator (fun _ => (1 : ℝ)) (la₂ n • (y - x₂ n))) := fun y => by
          by_cases hy : y ∈ S1 ∩ S2
          · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show la₂ n • (y - x₂ n) ∈ Metric.closedBall (0 : R3) R from hy.2), hfn_eq y, hgn_eq y, mul_pow]
            have hlt1 : la₁ n / la₂ n ≤ 1 := by
              have h := inv_strictAnti₀ hB_pos h2; rw [inv_div] at h
              exact h.le.trans (inv_le_one_of_one_le₀ hB_ge1)
            have hsq : Real.sqrt (la₁ n) ^ 5 * Real.sqrt (la₂ n) = (la₁ n / la₂ n) ^ 2 * Real.sqrt (la₁ n / la₂ n) * la₂ n ^ 3 := by
              have hsr2 : Real.sqrt (la₂ n) ≠ 0 := (Real.sqrt_pos.mpr (hla₂ n)).ne'
              have hsq1 : Real.sqrt (la₁ n) ^ 2 = la₁ n := Real.sq_sqrt (hla₁ n).le
              have hsq2 : Real.sqrt (la₂ n) ^ 2 = la₂ n := Real.sq_sqrt (hla₂ n).le
              have h1 : (la₁ n / la₂ n) ^ 2 * (Real.sqrt (la₁ n) / Real.sqrt (la₂ n)) * la₂ n ^ 3 =
                  la₁ n ^ 2 * Real.sqrt (la₁ n) * la₂ n / Real.sqrt (la₂ n) := by
                field_simp [hsr2, (hla₂ n).ne']
              rw [Real.sqrt_div (hla₁ n).le, h1, eq_div_iff hsr2]
              calc Real.sqrt (la₁ n) ^ 5 * Real.sqrt (la₂ n) * Real.sqrt (la₂ n)
                  = (Real.sqrt (la₁ n) ^ 2) ^ 2 * Real.sqrt (la₁ n) * (Real.sqrt (la₂ n) ^ 2) := by ring
                _ = la₁ n ^ 2 * Real.sqrt (la₁ n) * la₂ n := by rw [hsq1, hsq2]
            have hcoef_le : Real.sqrt (la₁ n) ^ 5 * Real.sqrt (la₂ n) ≤ Real.sqrt (la₁ n / la₂ n) * la₂ n ^ 3 := by
              rw [hsq]
              have h2le : (la₁ n / la₂ n) ^ 2 ≤ 1 := by nlinarith [div_nonneg (hla₁ n).le (hla₂ n).le]
              have hpos : 0 ≤ Real.sqrt (la₁ n / la₂ n) * la₂ n ^ 3 := mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (hla₂ n).le 3)
              calc (la₁ n / la₂ n) ^ 2 * Real.sqrt (la₁ n / la₂ n) * la₂ n ^ 3
                  = (la₁ n / la₂ n) ^ 2 * (Real.sqrt (la₁ n / la₂ n) * la₂ n ^ 3) := by ring
                _ ≤ 1 * (Real.sqrt (la₁ n / la₂ n) * la₂ n ^ 3) := mul_le_mul_of_nonneg_right h2le hpos
                _ = Real.sqrt (la₁ n / la₂ n) * la₂ n ^ 3 := one_mul _
            have hK : ‖(φ₁ : R3 → ℂ) (la₁ n • (y - x₁ n))‖ ^ 5 * ‖(φ₂ : R3 → ℂ) (la₂ n • (y - x₂ n))‖ ≤ K1 ^ 5 * K2 :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hM1_bd _) 5) (hM2_bd _) (norm_nonneg _) (by positivity)
            have hK_nn : 0 ≤ ‖(φ₁ : R3 → ℂ) (la₁ n • (y - x₁ n))‖ ^ 5 * ‖(φ₂ : R3 → ℂ) (la₂ n • (y - x₂ n))‖ := by positivity
            have hc_nn : 0 ≤ Real.sqrt (la₁ n / la₂ n) * la₂ n ^ 3 := mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (hla₂ n).le 3)
            have hm := mul_le_mul hcoef_le hK hK_nn hc_nn
            calc Real.sqrt (la₁ n) ^ 5 * ‖(φ₁ : R3 → ℂ) (la₁ n • (y - x₁ n))‖ ^ 5 *
                  (Real.sqrt (la₂ n) * ‖(φ₂ : R3 → ℂ) (la₂ n • (y - x₂ n))‖)
                = (Real.sqrt (la₁ n) ^ 5 * Real.sqrt (la₂ n)) *
                    (‖(φ₁ : R3 → ℂ) (la₁ n • (y - x₁ n))‖ ^ 5 * ‖(φ₂ : R3 → ℂ) (la₂ n • (y - x₂ n))‖) := by ring
              _ ≤ (Real.sqrt (la₁ n / la₂ n) * la₂ n ^ 3) * (K1 ^ 5 * K2) := hm
              _ = Real.sqrt (la₁ n / la₂ n) * (K1 ^ 5 * K2) * (la₂ n ^ 3 * 1) := by ring
          · have h1p := hla₁ n; have h2p := hla₂ n; rw [Set.indicator_of_notMem hy]; exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
              (Set.indicator_nonneg (fun _ _ => by norm_num) _))
        have hint_rhs : Integrable (fun y : R3 => la₂ n ^ 3 * (Metric.closedBall (0 : R3) R).indicator (fun _ => (1 : ℝ)) (la₂ n • (y - x₂ n))) volume := by
          have h1_ball : Integrable ((Metric.closedBall (0 : R3) R).indicator (fun _ : R3 => (1 : ℝ))) volume :=
            (integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const (C := (1 : ℝ)) (hs := hVR_lt.ne))
          exact ((h1_ball.comp_smul (hla₂ n).ne').comp_sub_right (x₂ n)).const_mul (la₂ n ^ 3)
        have hmono := integral_mono (hprod_int.indicator (hS1_m.inter hS2_m))
          (hint_rhs.const_mul (Real.sqrt (la₁ n / la₂ n) * (K1 ^ 5 * K2))) hle_pt
        rw [integral_const_mul, integral_const_mul,
          integral_sub_right_eq_self (fun y : R3 => (Metric.closedBall (0 : R3) R).indicator (fun _ : R3 => (1 : ℝ)) (la₂ n • y)) (x₂ n),
          Measure.integral_comp_smul_of_nonneg (μ := volume) (f := (Metric.closedBall (0 : R3) R).indicator (fun _ : R3 => (1 : ℝ)))
            (la₂ n) (hR := (hla₂ n).le),
          finrank_R3_lp, smul_eq_mul,
          integral_indicator measurableSet_closedBall, setIntegral_const, Measure.real_def, smul_eq_mul, mul_one] at hmono
        have hsimp2 : Real.sqrt (la₁ n / la₂ n) * (K1 ^ 5 * K2) * (la₂ n ^ 3 * ((la₂ n ^ 3)⁻¹ * VR)) =
            Real.sqrt (la₁ n / la₂ n) * (K1 ^ 5 * K2) * VR := by
          rw [← mul_assoc (la₂ n ^ 3), mul_inv_cancel₀ (pow_ne_zero 3 (hla₂ n).ne'), one_mul]
        rw [hsimp2] at hmono
        refine lt_of_le_of_lt hmono ?_
        have hinv : la₁ n / la₂ n < B⁻¹ := by
          have h := inv_strictAnti₀ hB_pos h2; rwa [inv_div] at h
        have hsr : Real.sqrt (la₁ n / la₂ n) < (Real.sqrt B)⁻¹ := by
          rw [← Real.sqrt_inv]; exact Real.sqrt_lt_sqrt (div_nonneg (hla₁ n).le (hla₂ n).le) hinv
        have hB_big : 4 * P_bd / ε < Real.sqrt B := by
          have hlt : (4 * P_bd / ε) ^ 2 < B := by linarith [le_max_right (1 : ℝ) ((4 * P_bd / ε) ^ 2 + 1)]
          have hsq := Real.sqrt_lt_sqrt (sq_nonneg _) hlt
          rwa [Real.sqrt_sq (by positivity)] at hsq
        have hsr_lt : Real.sqrt (la₁ n / la₂ n) < ε / (4 * P_bd) := by
          have h := inv_strictAnti₀ (by positivity : 0 < 4 * P_bd / ε) hB_big
          rw [inv_div] at h; exact hsr.trans h
        have hm1 : Real.sqrt (la₁ n / la₂ n) * (K1 ^ 5 * K2) * VR ≤ Real.sqrt (la₁ n / la₂ n) * P_bd := by
          dsimp only [P_bd]; nlinarith [show 0 ≤ Real.sqrt (la₁ n / la₂ n) * (K1 ^ 5 * K2) by positivity]
        have hm2 : Real.sqrt (la₁ n / la₂ n) * P_bd < ε / 4 := by
          have h := mul_lt_mul_of_pos_right hsr_lt hP_pos
          have heq : ε / (4 * P_bd) * P_bd = ε / 4 := by field_simp [hP_pos.ne']
          linarith only [h, heq]
        linarith only [hm1, hm2]
      · -- Both ratios ≤ B: balls S1 and S2 are completely disjoint!
        push Not at h1 h2
        have hdist : 2 * Real.sqrt B * (R + 1) < Real.sqrt (la₁ n * la₂ n) * ‖x₁ n - x₂ n‖ := by
          dsimp only [M_orth] at horth_n; linarith only [horth_n, h1, h2]
        have hempty : S1 ∩ S2 = ∅ := by
          ext y; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
          intro hy1 hy2
          have hd1 : ‖y - x₁ n‖ ≤ R / la₁ n := by
            have h := hy1; rw [Set.mem_setOf_eq, Metric.mem_closedBall, dist_zero_right, norm_smul,
              Real.norm_eq_abs, abs_of_pos (hla₁ n)] at h
            exact (le_div_iff₀ (hla₁ n)).mpr (by linarith)
          have hd2 : ‖y - x₂ n‖ ≤ R / la₂ n := by
            have h := hy2; rw [Set.mem_setOf_eq, Metric.mem_closedBall, dist_zero_right, norm_smul,
              Real.norm_eq_abs, abs_of_pos (hla₂ n)] at h
            exact (le_div_iff₀ (hla₂ n)).mpr (by linarith)
          have htri : ‖x₁ n - x₂ n‖ ≤ ‖y - x₁ n‖ + ‖y - x₂ n‖ := by
            have heq : x₁ n - x₂ n = -(y - x₁ n) + (y - x₂ n) := by abel
            rw [heq]; exact (norm_add_le _ _).trans (by rw [norm_neg])
          have hsum : Real.sqrt (la₁ n * la₂ n) * (R / la₁ n + R / la₂ n) ≤ 2 * Real.sqrt B * R := by
            have hsr_mul : Real.sqrt (la₁ n * la₂ n) = Real.sqrt (la₁ n) * Real.sqrt (la₂ n) :=
              Real.sqrt_mul (hla₁ n).le (la₂ n)
            have h1' : Real.sqrt (la₁ n * la₂ n) * (R / la₁ n) = Real.sqrt (la₂ n / la₁ n) * R := by
              have hsr1 : Real.sqrt (la₁ n) ≠ 0 := (Real.sqrt_pos.mpr (hla₁ n)).ne'
              have hsq1 : Real.sqrt (la₁ n) ^ 2 = la₁ n := Real.sq_sqrt (hla₁ n).le
              calc Real.sqrt (la₁ n * la₂ n) * (R / la₁ n)
                  = Real.sqrt (la₁ n) * Real.sqrt (la₂ n) * (R / (Real.sqrt (la₁ n) ^ 2)) := by rw [hsr_mul, hsq1]
                _ = Real.sqrt (la₂ n) / Real.sqrt (la₁ n) * R := by field_simp [hsr1]
                _ = Real.sqrt (la₂ n / la₁ n) * R := by rw [Real.sqrt_div (hla₂ n).le]
            have h2' : Real.sqrt (la₁ n * la₂ n) * (R / la₂ n) = Real.sqrt (la₁ n / la₂ n) * R := by
              have hsr2 : Real.sqrt (la₂ n) ≠ 0 := (Real.sqrt_pos.mpr (hla₂ n)).ne'
              have hsq2 : Real.sqrt (la₂ n) ^ 2 = la₂ n := Real.sq_sqrt (hla₂ n).le
              calc Real.sqrt (la₁ n * la₂ n) * (R / la₂ n)
                  = Real.sqrt (la₁ n) * Real.sqrt (la₂ n) * (R / (Real.sqrt (la₂ n) ^ 2)) := by rw [hsr_mul, hsq2]
                _ = Real.sqrt (la₁ n) / Real.sqrt (la₂ n) * R := by field_simp [hsr2]
                _ = Real.sqrt (la₁ n / la₂ n) * R := by rw [Real.sqrt_div (hla₁ n).le]
            have hs1 : Real.sqrt (la₂ n / la₁ n) ≤ Real.sqrt B := Real.sqrt_le_sqrt h2
            have hs2 : Real.sqrt (la₁ n / la₂ n) ≤ Real.sqrt B := Real.sqrt_le_sqrt h1
            have hmul : Real.sqrt (la₁ n * la₂ n) * (R / la₁ n + R / la₂ n) =
                Real.sqrt (la₁ n * la₂ n) * (R / la₁ n) + Real.sqrt (la₁ n * la₂ n) * (R / la₂ n) := by ring
            rw [hmul, h1', h2']
            nlinarith [hR_pos]
          have hm := mul_le_mul_of_nonneg_left (htri.trans (add_le_add hd1 hd2)) (Real.sqrt_nonneg (la₁ n * la₂ n))
          have hBsr : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
          nlinarith only [hdist, hm, hsum, hBsr]
        rw [hempty]; simp only [Set.indicator_empty, integral_zero]; linarith
  linarith only [hsplit, ht1_lt, ht2_lt, hcore_lt, hε]

lemma L6_orth_two_profiles_tendsto_zero (φ₁ φ₂ : SchwartzMap R3 ℂ) (ψ₁ ψ₂ : ℕ → SchwartzMap R3 ℂ)
    (la₁ la₂ : ℕ → ℝ) (x₁ x₂ : ℕ → R3) (τ₁ τ₂ : ℕ → ℝ)
    (hψ₁ : ∀ n, 0 < la₁ n ∧ ∀ y, (ψ₁ n : R3 → ℂ) y =
      Ufree (-(τ₁ n)) (fun z => ((Real.sqrt (la₁ n) : ℝ) : ℂ) * φ₁ (la₁ n • (z - x₁ n))) y)
    (hψ₂ : ∀ n, 0 < la₂ n ∧ ∀ y, (ψ₂ n : R3 → ℂ) y =
      Ufree (-(τ₂ n)) (fun z => ((Real.sqrt (la₂ n) : ℝ) : ℂ) * φ₂ (la₂ n • (z - x₂ n))) y)
    (hτ₁ : (∀ n, τ₁ n = 0) ∨ (∀ M : ℝ, ∃ N, ∀ n ≥ N, M ≤ la₁ n ^ 2 * τ₁ n) ∨
      (∀ M : ℝ, ∃ N, ∀ n ≥ N, la₁ n ^ 2 * τ₁ n ≤ -M))
    (hτ₂ : (∀ n, τ₂ n = 0) ∨ (∀ M : ℝ, ∃ N, ∀ n ≥ N, M ≤ la₂ n ^ 2 * τ₂ n) ∨
      (∀ M : ℝ, ∃ N, ∀ n ≥ N, la₂ n ^ 2 * τ₂ n ≤ -M))
    (horth : OrthPair la₁ la₂ x₁ x₂ τ₁ τ₂)
    (E_b : ℝ) (hEb : 0 < E_b) (hE₁ : ∀ n, NLSCritical.energy (ψ₁ n) ≤ E_b) (hE₂ : ∀ n, NLSCritical.energy (ψ₂ n) ≤ E_b) :
    Tendsto (fun n => ∫ y : R3, ‖(ψ₁ n : R3 → ℂ) y‖ ^ 5 * ‖(ψ₂ n : R3 → ℂ) y‖ +
      ‖(ψ₁ n : R3 → ℂ) y‖ * ‖(ψ₂ n : R3 → ℂ) y‖ ^ 5) atTop (𝓝 0) := by
  have hL6_bd : ∀ (w : SchwartzMap R3 ℂ), NLSCritical.energy (w : R3 → ℂ) ≤ E_b →
      ∫ y : R3, ‖(w : R3 → ℂ) y‖ ^ 6 ≤ 6 * E_b := fun w hw => by
    have hE := energy_eq_h1_plus_L6 w
    have hkin : 0 ≤ 2 * Real.pi ^ 2 * h1NormSq w := mul_nonneg (by positivity) (h1NormSq_nonneg w)
    linarith only [hE, hw, hkin]
  have hcross_int : ∀ (f g : SchwartzMap R3 ℂ),
      Integrable (fun y : R3 => ‖(f : R3 → ℂ) y‖ ^ 5 * ‖(g : R3 → ℂ) y‖ + ‖(f : R3 → ℂ) y‖ * ‖(g : R3 → ℂ) y‖ ^ 5) volume := fun f g => by
    have hf6 := (f.memLp 6 volume).integrable_norm_pow (by norm_num)
    have hg6 := (g.memLp 6 volume).integrable_norm_pow (by norm_num)
    refine ((hf6.const_mul 2).add (hg6.const_mul 2)).mono'
      (((f.continuous.norm.pow 5).mul g.continuous.norm).add (f.continuous.norm.mul (g.continuous.norm.pow 5))).aestronglyMeasurable
      (of_forall fun y => by
        rw [Real.norm_of_nonneg (by positivity)]
        have h1 := amgm_pow6_51 (norm_nonneg (f y)) (norm_nonneg (g y)) one_pos
        have h2 := amgm_pow6_51 (norm_nonneg (g y)) (norm_nonneg (f y)) one_pos
        have hc1 : ‖(f : R3 → ℂ) y‖ ^ 5 * ‖(g : R3 → ℂ) y‖ = ‖(g : R3 → ℂ) y‖ * ‖(f : R3 → ℂ) y‖ ^ 5 := mul_comm _ _
        have hc2 : ‖(f : R3 → ℂ) y‖ * ‖(g : R3 → ℂ) y‖ ^ 5 = ‖(g : R3 → ℂ) y‖ ^ 5 * ‖(f : R3 → ℂ) y‖ := mul_comm _ _
        simp only [one_pow, inv_one, mul_one] at h1 h2; dsimp only [Pi.add_apply]
        linarith only [h1, h2, hc1, hc2, pow_nonneg (norm_nonneg (f y)) 6, pow_nonneg (norm_nonneg (g y)) 6])
  -- Helper: if one of ∫‖ψ₁‖^6 or ∫‖ψ₂‖^6 → 0, then cross terms → 0 by Young
  have hkill : ∀ (A B : ℕ → SchwartzMap R3 ℂ), (∀ n, ∫ y : R3, ‖(B n : R3 → ℂ) y‖ ^ 6 ≤ 6 * E_b) →
      Tendsto (fun n => ∫ y : R3, ‖(A n : R3 → ℂ) y‖ ^ 6) atTop (𝓝 0) →
      Tendsto (fun n => ∫ y : R3, ‖(A n : R3 → ℂ) y‖ ^ 5 * ‖(B n : R3 → ℂ) y‖ +
        ‖(A n : R3 → ℂ) y‖ * ‖(B n : R3 → ℂ) y‖ ^ 5) atTop (𝓝 0) := by
    intro A B hB6 hA_lim
    rw [Metric.tendsto_atTop] at hA_lim ⊢
    intro ε hε
    set c1 : ℝ := (ε / (20 * E_b)) ^ (1 / 6 : ℝ)
    have hc1_pos : 0 < c1 := by positivity
    have hc1_6 : 5 * c1 ^ 6 / 6 * (6 * E_b) = ε / 4 := by
      dsimp only [c1]; rw [← Real.rpow_natCast ((ε / (20 * E_b)) ^ (1 / 6 : ℝ)), ← Real.rpow_mul (by positivity)]
      norm_num; field_simp [hEb.ne']; norm_num
    set c2 : ℝ := (24 * E_b / ε) ^ (1 / 30 : ℝ)
    have hc2_pos : 0 < c2 := by positivity
    have hc2_30 : (c2⁻¹ ^ 30 / 6) * (6 * E_b) = ε / 24 := by
      dsimp only [c2]; rw [inv_pow, ← Real.rpow_natCast ((24 * E_b / ε) ^ (1 / 30 : ℝ)), ← Real.rpow_mul (by positivity)]
      norm_num; field_simp [hEb.ne', hε.ne']
    set KA : ℝ := c1⁻¹ ^ 30 / 6 + 5 * c2 ^ 6 / 6 + 1
    have hKA_pos : 0 < KA := by positivity
    obtain ⟨N₀, hN₀⟩ := hA_lim (ε / (4 * KA)) (by positivity)
    refine ⟨N₀, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => by positivity)]
    have hA6_int := ((A n).memLp 6 volume).integrable_norm_pow (by norm_num)
    have hB6_int := ((B n).memLp 6 volume).integrable_norm_pow (by norm_num)
    have hmono := integral_mono (hcross_int (A n) (B n))
      ((hA6_int.const_mul KA).add (hB6_int.const_mul (5 * c1 ^ 6 / 6 + c2⁻¹ ^ 30 / 6))) fun y => by
      have ht1 := amgm_pow6_51 (norm_nonneg ((B n : R3 → ℂ) y)) (norm_nonneg ((A n : R3 → ℂ) y)) hc2_pos
      have ht2 := amgm_pow6_51 (norm_nonneg ((A n : R3 → ℂ) y)) (norm_nonneg ((B n : R3 → ℂ) y)) hc1_pos
      have hc : ‖(A n : R3 → ℂ) y‖ ^ 5 * ‖(B n : R3 → ℂ) y‖ = ‖(B n : R3 → ℂ) y‖ * ‖(A n : R3 → ℂ) y‖ ^ 5 := mul_comm _ _
      have hK : (c1⁻¹ ^ 30 / 6 + 5 * c2 ^ 6 / 6) * ‖(A n : R3 → ℂ) y‖ ^ 6 ≤ KA * ‖(A n : R3 → ℂ) y‖ ^ 6 :=
        mul_le_mul_of_nonneg_right (by dsimp only [KA]; linarith) (by positivity)
      dsimp only [Pi.add_apply]
      linarith only [ht1, ht2, hc, hK,
        show (c1⁻¹ ^ 30 / 6 + 5 * c2 ^ 6 / 6) * ‖(A n : R3 → ℂ) y‖ ^ 6 =
          c1⁻¹ ^ 30 / 6 * ‖(A n : R3 → ℂ) y‖ ^ 6 + 5 * c2 ^ 6 / 6 * ‖(A n : R3 → ℂ) y‖ ^ 6 by ring,
        show (5 * c1 ^ 6 / 6 + c2⁻¹ ^ 30 / 6) * ‖(B n : R3 → ℂ) y‖ ^ 6 =
          5 * c1 ^ 6 / 6 * ‖(B n : R3 → ℂ) y‖ ^ 6 + c2⁻¹ ^ 30 / 6 * ‖(B n : R3 → ℂ) y‖ ^ 6 by ring]
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add (hA6_int.const_mul _) (hB6_int.const_mul _), integral_const_mul, integral_const_mul] at hmono
    have hA_lt := hN₀ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => by positivity)] at hA_lt
    have hA_term : KA * ∫ y : R3, ‖(A n : R3 → ℂ) y‖ ^ 6 < ε / 4 := by
      have h := mul_lt_mul_of_pos_left hA_lt hKA_pos
      have heq : KA * (ε / (4 * KA)) = ε / 4 := by field_simp [hKA_pos.ne']
      linarith only [h, heq]
    have hB_term : (5 * c1 ^ 6 / 6 + c2⁻¹ ^ 30 / 6) * ∫ y : R3, ‖(B n : R3 → ℂ) y‖ ^ 6 ≤ ε / 4 + ε / 24 := by
      have hm := mul_le_mul_of_nonneg_left (hB6 n) (by positivity : 0 ≤ 5 * c1 ^ 6 / 6 + c2⁻¹ ^ 30 / 6)
      linarith only [hm, hc1_6, hc2_30,
        show (5 * c1 ^ 6 / 6 + c2⁻¹ ^ 30 / 6) * (6 * E_b) = 5 * c1 ^ 6 / 6 * (6 * E_b) + c2⁻¹ ^ 30 / 6 * (6 * E_b) by ring]
    linarith only [hmono, hA_term, hB_term, hε]
  rcases hτ₁ with hτ₁0 | hτ₁_div
  · rcases hτ₂ with hτ₂0 | hτ₂_div
    · -- Both τ₁ = 0 and τ₂ = 0: pure spatial decoupling!
      have hψ₁_z : ∀ n y, (ψ₁ n : R3 → ℂ) y = ((Real.sqrt (la₁ n) : ℝ) : ℂ) * φ₁ (la₁ n • (y - x₁ n)) := fun n y => by
        rw [(hψ₁ n).2 y, hτ₁0 n, neg_zero]
        obtain ⟨sc, hsc⟩ := schwartz_rescale_translate φ₁ (hψ₁ n).1 (x₁ n)
        have hfn : (fun z => ((Real.sqrt (la₁ n) : ℝ) : ℂ) * φ₁ (la₁ n • (z - x₁ n))) = (sc : R3 → ℂ) :=
          funext fun z => (hsc z).symm
        rw [hfn]; unfold Ufree; rw [U_zero_eq_self sc y, hsc y]
      have hψ₂_z : ∀ n y, (ψ₂ n : R3 → ℂ) y = ((Real.sqrt (la₂ n) : ℝ) : ℂ) * φ₂ (la₂ n • (y - x₂ n)) := fun n y => by
        rw [(hψ₂ n).2 y, hτ₂0 n, neg_zero]
        obtain ⟨sc, hsc⟩ := schwartz_rescale_translate φ₂ (hψ₂ n).1 (x₂ n)
        have hfn : (fun z => ((Real.sqrt (la₂ n) : ℝ) : ℂ) * φ₂ (la₂ n • (z - x₂ n))) = (sc : R3 → ℂ) :=
          funext fun z => (hsc z).symm
        rw [hfn]; unfold Ufree; rw [U_zero_eq_self sc y, hsc y]
      have horth_sp1 : ∀ M : ℝ, ∃ N, ∀ n ≥ N, M ≤ la₁ n / la₂ n + la₂ n / la₁ n +
          Real.sqrt (la₁ n * la₂ n) * ‖x₁ n - x₂ n‖ := fun M => by
        obtain ⟨N, hN⟩ := horth M
        refine ⟨N, fun n hn => ?_⟩
        have h := hN n hn
        rw [hτ₁0 n, hτ₂0 n, sub_self, abs_zero, mul_zero, add_zero] at h
        exact h
      have horth_sp2 : ∀ M : ℝ, ∃ N, ∀ n ≥ N, M ≤ la₂ n / la₁ n + la₁ n / la₂ n +
          Real.sqrt (la₂ n * la₁ n) * ‖x₂ n - x₁ n‖ := fun M => by
        obtain ⟨N, hN⟩ := horth_sp1 M
        refine ⟨N, fun n hn => ?_⟩
        have h := hN n hn
        rw [mul_comm (la₂ n) (la₁ n), norm_sub_rev (x₂ n) (x₁ n)]
        linarith only [h]
      have hlim1 := L6_orth_spatial_tendsto_zero φ₁ φ₂ la₁ la₂ x₁ x₂ (fun n => (hψ₁ n).1) (fun n => (hψ₂ n).1) horth_sp1
      have hlim2 := L6_orth_spatial_tendsto_zero φ₂ φ₁ la₂ la₁ x₂ x₁ (fun n => (hψ₂ n).1) (fun n => (hψ₁ n).1) horth_sp2
      have hsum := hlim1.add hlim2
      rw [add_zero] at hsum
      refine hsum.congr fun n => ?_
      have hi1 : Integrable (fun y : R3 => ‖(ψ₁ n : R3 → ℂ) y‖ ^ 5 * ‖(ψ₂ n : R3 → ℂ) y‖) volume := by
        refine (hcross_int (ψ₁ n) (ψ₂ n)).mono' (((ψ₁ n).continuous.norm.pow 5).mul (ψ₂ n).continuous.norm).aestronglyMeasurable
          (of_forall fun y => by rw [Real.norm_of_nonneg (by positivity)]; linarith [show (0 : ℝ) ≤ ‖(ψ₁ n : R3 → ℂ) y‖ * ‖(ψ₂ n : R3 → ℂ) y‖ ^ 5 by positivity])
      have hi2 : Integrable (fun y : R3 => ‖(ψ₁ n : R3 → ℂ) y‖ * ‖(ψ₂ n : R3 → ℂ) y‖ ^ 5) volume := by
        refine (hcross_int (ψ₁ n) (ψ₂ n)).mono' ((ψ₁ n).continuous.norm.mul ((ψ₂ n).continuous.norm.pow 5)).aestronglyMeasurable
          (of_forall fun y => by rw [Real.norm_of_nonneg (by positivity)]; linarith [show (0 : ℝ) ≤ ‖(ψ₁ n : R3 → ℂ) y‖ ^ 5 * ‖(ψ₂ n : R3 → ℂ) y‖ by positivity])
      rw [integral_add hi1 hi2]
      congr 1
      · refine integral_congr_ae (of_forall fun y => by dsimp only; rw [← hψ₁_z n y, ← hψ₂_z n y])
      · refine integral_congr_ae (of_forall fun y => by dsimp only; rw [← hψ₁_z n y, ← hψ₂_z n y, mul_comm])
    · -- ψ₂ disperses
      have hlim := hkill ψ₂ ψ₁ (fun n => hL6_bd (ψ₁ n) (hE₁ n))
        (L6_profile_dispersive_tendsto_zero φ₂ ψ₂ la₂ x₂ τ₂ hψ₂ hτ₂_div)
      refine hlim.congr fun n => integral_congr_ae (of_forall fun y => by ring)
  · -- ψ₁ disperses
    exact hkill ψ₁ ψ₂ (fun n => hL6_bd (ψ₂ n) (hE₂ n))
      (L6_profile_dispersive_tendsto_zero φ₁ ψ₁ la₁ x₁ τ₁ hψ₁ hτ₁_div)

lemma energy_sum_orth_profiles_le {J : ℕ} (E_b : ℝ) (hEb : 0 < E_b)
    (φ : Fin J → SchwartzMap R3 ℂ) (la : Fin J → ℕ → ℝ) (x : Fin J → ℕ → R3)
    (τ : Fin J → ℕ → ℝ) (ψ : Fin J → ℕ → SchwartzMap R3 ℂ)
    (hψ : ∀ j n, 0 < la j n ∧ ∀ y, (ψ j n : R3 → ℂ) y =
      Ufree (-(τ j n)) (fun z => ((Real.sqrt (la j n) : ℝ) : ℂ) * φ j (la j n • (z - x j n))) y)
    (hτ : ∀ j, (∀ n, τ j n = 0) ∨ (∀ M : ℝ, ∃ N, ∀ n ≥ N, M ≤ la j n ^ 2 * τ j n) ∨
      (∀ M : ℝ, ∃ N, ∀ n ≥ N, la j n ^ 2 * τ j n ≤ -M))
    (horth : ∀ i j, i ≠ j → OrthPair (la i) (la j) (x i) (x j) (τ i) (τ j))
    (hE : ∀ j n, NLSCritical.energy (ψ j n) ≤ E_b) :
    ∀ s : Finset (Fin J), ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N,
      NLSCritical.energy ((∑ j ∈ s, ψ j n : SchwartzMap R3 ℂ) : R3 → ℂ) ≤
        (∑ j ∈ s, NLSCritical.energy (ψ j n)) + ε := by
  classical
  intro s
  induction s using Finset.cons_induction with
  | empty =>
    intro ε hε; refine ⟨0, fun _ _ => ?_⟩
    simp only [Finset.sum_empty, zero_add]
    unfold NLSCritical.energy
    have h0 : ((0 : SchwartzMap R3 ℂ) : R3 → ℂ) = fun _ => 0 := rfl
    rw [h0]; simp [fderiv_const]; exact hε.le
  | cons a s has ih =>
    intro ε hε
    obtain ⟨N_s, hN_s⟩ := ih (ε / 2) (by positivity)
    -- Cross terms between ψ a n and ∑ j ∈ s, ψ j n vanish!
    -- 1. Kinetic cross term: h1Inner (ψ a n) (∑ j ∈ s, ψ j n) = ∑ j ∈ s, h1Inner (ψ a n) (ψ j n) → 0
    have hkin_lim : Tendsto (fun n => 4 * Real.pi ^ 2 * h1Inner (ψ a n) (∑ j ∈ s, ψ j n)) atTop (𝓝 0) := by
      have hterm : ∀ j ∈ s, Tendsto (fun n => h1Inner (ψ a n) (ψ j n)) atTop (𝓝 0) := fun j hj => by
        have hne : a ≠ j := fun h => has (h ▸ hj)
        have hW := W0Int_orth_tendsto_zero (φ a) (φ j) (ψ a) (la a) (la j) (x a) (x j) (τ a) (τ j)
          (hψ a) (fun n => (hψ j n).1) (horth a j hne)
        refine hW.congr fun n => ?_
        exact W0Int_eq_h1Inner_profile (ψ a n) (φ j) (ψ j n) (hψ j n).1 (x j n) (τ j n) (hψ j n).2
      have hsum_lim : Tendsto (fun n => ∑ j ∈ s, h1Inner (ψ a n) (ψ j n)) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum s hterm
      have hlin_all : ∀ (u : Finset (Fin J)) (n : ℕ), h1Inner (ψ a n) (∑ j ∈ u, ψ j n) = ∑ j ∈ u, h1Inner (ψ a n) (ψ j n) := fun u n => by
        induction u using Finset.cons_induction with
        | empty =>
          simp only [Finset.sum_empty]; unfold h1Inner
          simp_rw [fourier_schwartz_zero, star_zero, mul_zero, Complex.zero_re, mul_zero, integral_zero]
        | cons b t hbt ih2 =>
          rw [Finset.sum_cons, Finset.sum_cons, h1Inner_symm (ψ a n), h1Inner_add_left,
            h1Inner_symm (ψ b n), h1Inner_symm _ (ψ a n), ih2]
      have hlin : ∀ n, h1Inner (ψ a n) (∑ j ∈ s, ψ j n) = ∑ j ∈ s, h1Inner (ψ a n) (ψ j n) := fun n => hlin_all s n
      have h4 := (tendsto_const_nhds (x := 4 * Real.pi ^ 2)).mul hsum_lim
      rw [mul_zero] at h4
      exact h4.congr fun n => by rw [hlin n]
    -- 2. L^6 cross term: ∫ (‖ψ a n‖^5 ‖∑_{j∈s} ψ j n‖ + ‖ψ a n‖ ‖∑_{j∈s} ψ j n‖^5) → 0
    have hL6_lim : ∀ j ∈ s, Tendsto (fun n => ∫ y : R3, ‖(ψ a n : R3 → ℂ) y‖ ^ 5 * ‖(ψ j n : R3 → ℂ) y‖ +
        ‖(ψ a n : R3 → ℂ) y‖ * ‖(ψ j n : R3 → ℂ) y‖ ^ 5) atTop (𝓝 0) := fun j hj => by
      have hne : a ≠ j := fun h => has (h ▸ hj)
      exact L6_orth_two_profiles_tendsto_zero (φ a) (φ j) (ψ a) (ψ j) (la a) (la j) (x a) (x j) (τ a) (τ j)
        (hψ a) (hψ j) (hτ a) (hτ j) (horth a j hne) E_b hEb (hE a) (hE j)
    set K_s : ℝ := (200 / 6 : ℝ) * ((s.card : ℝ) ^ 4 + 1)
    have hKs_pos : 0 < K_s := by positivity
    have hL6_sum : Tendsto (fun n => K_s * ∑ j ∈ s, ∫ y : R3, ‖(ψ a n : R3 → ℂ) y‖ ^ 5 * ‖(ψ j n : R3 → ℂ) y‖ +
        ‖(ψ a n : R3 → ℂ) y‖ * ‖(ψ j n : R3 → ℂ) y‖ ^ 5) atTop (𝓝 0) := by
      have hs0 : Tendsto (fun n => ∑ j ∈ s, ∫ y : R3, ‖(ψ a n : R3 → ℂ) y‖ ^ 5 * ‖(ψ j n : R3 → ℂ) y‖ +
          ‖(ψ a n : R3 → ℂ) y‖ * ‖(ψ j n : R3 → ℂ) y‖ ^ 5) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum s hL6_lim
      simpa [mul_zero] using (tendsto_const_nhds (x := K_s)).mul hs0
    rw [Metric.tendsto_atTop] at hkin_lim hL6_sum
    obtain ⟨N₁, hN₁⟩ := hkin_lim (ε / 4) (by positivity)
    obtain ⟨N₂, hN₂⟩ := hL6_sum (ε / 4) (by positivity)
    refine ⟨max N_s (max N₁ N₂), fun n hn => ?_⟩
    have hn_s : N_s ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    rw [Finset.sum_cons, Finset.sum_cons]
    set S_n : SchwartzMap R3 ℂ := ∑ j ∈ s, ψ j n
    have hE_add := energy_eq_h1_plus_L6 (ψ a n + S_n)
    have hE_a := energy_eq_h1_plus_L6 (ψ a n)
    have hE_S := energy_eq_h1_plus_L6 S_n
    have hkin_eq : 2 * Real.pi ^ 2 * h1NormSq (ψ a n + S_n) =
        2 * Real.pi ^ 2 * h1NormSq (ψ a n) + 2 * Real.pi ^ 2 * h1NormSq S_n +
          4 * Real.pi ^ 2 * h1Inner (ψ a n) S_n := by
      rw [h1NormSq_add]; ring
    have hkin_small : 4 * Real.pi ^ 2 * h1Inner (ψ a n) S_n < ε / 4 := by
      have h := hN₁ n hn1; rw [Real.dist_eq, sub_zero] at h
      exact (abs_lt.mp h).2
    -- Pointwise L6 cross bound
    have hL6_le : (1 / 6 : ℝ) * (∫ y : R3, ‖((ψ a n + S_n : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 6) ≤
        (1 / 6 : ℝ) * (∫ y : R3, ‖(ψ a n : R3 → ℂ) y‖ ^ 6) +
        (1 / 6 : ℝ) * (∫ y : R3, ‖(S_n : R3 → ℂ) y‖ ^ 6) +
        K_s * ∑ j ∈ s, ∫ y : R3, ‖(ψ a n : R3 → ℂ) y‖ ^ 5 * ‖(ψ j n : R3 → ℂ) y‖ +
          ‖(ψ a n : R3 → ℂ) y‖ * ‖(ψ j n : R3 → ℂ) y‖ ^ 5 := by
      have ha6 := ((ψ a n).memLp 6 volume).integrable_norm_pow (by norm_num)
      have hS6 := (S_n.memLp 6 volume).integrable_norm_pow (by norm_num)
      have hadd6 := ((ψ a n + S_n).memLp 6 volume).integrable_norm_pow (by norm_num)
      have hcj : ∀ j ∈ s, Integrable (fun y : R3 => ‖(ψ a n : R3 → ℂ) y‖ ^ 5 * ‖(ψ j n : R3 → ℂ) y‖ +
          ‖(ψ a n : R3 → ℂ) y‖ * ‖(ψ j n : R3 → ℂ) y‖ ^ 5) volume := fun j _ => by
        have hj6 := ((ψ j n).memLp 6 volume).integrable_norm_pow (by norm_num)
        refine ((ha6.const_mul 2).add (hj6.const_mul 2)).mono'
          ((((ψ a n).continuous.norm.pow 5).mul (ψ j n).continuous.norm).add
            ((ψ a n).continuous.norm.mul ((ψ j n).continuous.norm.pow 5))).aestronglyMeasurable
          (of_forall fun y => by
            rw [Real.norm_of_nonneg (by positivity)]
            have h1 := amgm_pow6_51 (norm_nonneg ((ψ a n : R3 → ℂ) y)) (norm_nonneg ((ψ j n : R3 → ℂ) y)) one_pos
            have h2 := amgm_pow6_51 (norm_nonneg ((ψ j n : R3 → ℂ) y)) (norm_nonneg ((ψ a n : R3 → ℂ) y)) one_pos
            simp only [one_pow, inv_one, mul_one] at h1 h2; dsimp only [Pi.add_apply]
            linarith only [h1, h2, mul_comm (‖(ψ a n : R3 → ℂ) y‖ ^ 5) ‖(ψ j n : R3 → ℂ) y‖,
              mul_comm ‖(ψ a n : R3 → ℂ) y‖ (‖(ψ j n : R3 → ℂ) y‖ ^ 5),
              pow_nonneg (norm_nonneg ((ψ a n : R3 → ℂ) y)) 6, pow_nonneg (norm_nonneg ((ψ j n : R3 → ℂ) y)) 6])
      have hmono := integral_mono hadd6 ((ha6.add hS6).add ((integrable_finsetSum s hcj).const_mul (6 * K_s))) fun y => by
        have hc := norm_add_pow6_cross_le ((ψ a n : R3 → ℂ) y) ((S_n : R3 → ℂ) y)
        have hSy : ‖(S_n : R3 → ℂ) y‖ ≤ ∑ j ∈ s, ‖(ψ j n : R3 → ℂ) y‖ := by
          dsimp only [S_n]; rw [schwartz_sum_apply]; exact norm_sum_le s _
        have hS5 : ‖(S_n : R3 → ℂ) y‖ ^ 5 ≤ (s.card : ℝ) ^ 4 * ∑ j ∈ s, ‖(ψ j n : R3 → ℂ) y‖ ^ 5 := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) hSy 5
          have h2 := finset_sum_pow_le s (f := fun j => ‖(ψ j n : R3 → ℂ) y‖) (fun _ _ => norm_nonneg _) (m := 5) (by norm_num)
          exact h1.trans h2
        have ht1 : ‖(ψ a n : R3 → ℂ) y‖ ^ 5 * ‖(S_n : R3 → ℂ) y‖ ≤
            ∑ j ∈ s, ‖(ψ a n : R3 → ℂ) y‖ ^ 5 * ‖(ψ j n : R3 → ℂ) y‖ := by
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hSy (by positivity)
        have ht2 : ‖(ψ a n : R3 → ℂ) y‖ * ‖(S_n : R3 → ℂ) y‖ ^ 5 ≤
            (s.card : ℝ) ^ 4 * ∑ j ∈ s, ‖(ψ a n : R3 → ℂ) y‖ * ‖(ψ j n : R3 → ℂ) y‖ ^ 5 := by
          rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((s.card : ℝ) ^ 4), mul_assoc]
          exact mul_le_mul_of_nonneg_left hS5 (norm_nonneg _)
        have hsum_nn : 0 ≤ ∑ j ∈ s, (‖(ψ a n : R3 → ℂ) y‖ ^ 5 * ‖(ψ j n : R3 → ℂ) y‖ +
            ‖(ψ a n : R3 → ℂ) y‖ * ‖(ψ j n : R3 → ℂ) y‖ ^ 5) := Finset.sum_nonneg fun _ _ => by positivity
        have hcomb : 200 * (‖(ψ a n : R3 → ℂ) y‖ ^ 5 * ‖(S_n : R3 → ℂ) y‖ + ‖(ψ a n : R3 → ℂ) y‖ * ‖(S_n : R3 → ℂ) y‖ ^ 5) ≤
            6 * K_s * ∑ j ∈ s, (‖(ψ a n : R3 → ℂ) y‖ ^ 5 * ‖(ψ j n : R3 → ℂ) y‖ +
              ‖(ψ a n : R3 → ℂ) y‖ * ‖(ψ j n : R3 → ℂ) y‖ ^ 5) := by
          have h6K : 6 * K_s = 200 * ((s.card : ℝ) ^ 4 + 1) := by dsimp only [K_s]; ring
          rw [h6K, Finset.sum_add_distrib]
          have h1_nn : 0 ≤ ∑ j ∈ s, ‖(ψ a n : R3 → ℂ) y‖ ^ 5 * ‖(ψ j n : R3 → ℂ) y‖ := Finset.sum_nonneg fun _ _ => by positivity
          have h2_nn : 0 ≤ ∑ j ∈ s, ‖(ψ a n : R3 → ℂ) y‖ * ‖(ψ j n : R3 → ℂ) y‖ ^ 5 := Finset.sum_nonneg fun _ _ => by positivity
          nlinarith [ht1, ht2, h1_nn, h2_nn, show (0 : ℝ) ≤ (s.card : ℝ) ^ 4 by positivity]
        simp only [Pi.add_apply, SchwartzMap.add_apply]
        linarith only [hc, hcomb, show (0 : ℝ) ≤ ‖(ψ a n : R3 → ℂ) y‖ ^ 5 * ‖(S_n : R3 → ℂ) y‖ + ‖(ψ a n : R3 → ℂ) y‖ * ‖(S_n : R3 → ℂ) y‖ ^ 5 by positivity]
      have haS6 : Integrable (fun y : R3 => ‖(ψ a n : R3 → ℂ) y‖ ^ 6 + ‖(S_n : R3 → ℂ) y‖ ^ 6) volume := ha6.add hS6
      simp only [Pi.add_apply] at hmono
      rw [integral_add haS6 ((integrable_finsetSum s hcj).const_mul _),
        integral_add ha6 hS6, integral_const_mul, integral_finsetSum s hcj] at hmono
      linarith only [hmono]
    have hL6_small : K_s * ∑ j ∈ s, ∫ y : R3, ‖(ψ a n : R3 → ℂ) y‖ ^ 5 * ‖(ψ j n : R3 → ℂ) y‖ +
        ‖(ψ a n : R3 → ℂ) y‖ * ‖(ψ j n : R3 → ℂ) y‖ ^ 5 < ε / 4 := by
      have h := hN₂ n hn2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hKs_pos.le (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity))] at h
      exact h
    have hS_bd := hN_s n hn_s
    linarith only [hE_add, hE_a, hE_S, hkin_eq, hkin_small, hL6_le, hL6_small, hS_bd]

-- ============================================================================
-- Section: Rescaled Nonlinear Profile PDE & Quintic Derivative Bounds
-- ============================================================================

lemma deriv_rescale_shift {g : ℝ → ℂ} (hg : Differentiable ℝ g) (c : ℂ) (a b t : ℝ) :
    deriv (fun r : ℝ => c * g (a * (r - b))) t = c * (a : ℂ) * deriv g (a * (t - b)) := by
  have haff : HasDerivAt (fun r : ℝ => a * (r - b)) a t := by
    have h1 : HasDerivAt (fun r : ℝ => r - b) 1 t := (hasDerivAt_id t).sub_const b
    simpa using h1.const_mul a
  have hcomp : HasDerivAt (fun r : ℝ => c * g (a * (r - b))) (c * (a • deriv g (a * (t - b)))) t :=
    ((hg (a * (t - b))).hasDerivAt.scomp t haff).const_mul c
  rw [hcomp.deriv, Complex.real_smul]; ring

lemma fderiv_rescale_translate_dir {f : R3 → ℂ} (hf : Differentiable ℝ f) (c : ℂ) (lam : ℝ) (x y v : R3) :
    fderiv ℝ (fun z : R3 => c * f (lam • (z - x))) y v =
      c * (lam : ℂ) * fderiv ℝ f (lam • (y - x)) v := by
  have haff : HasFDerivAt (fun z : R3 => lam • (z - x)) (lam • ContinuousLinearMap.id ℝ R3) y := by
    have h1 : (fun z : R3 => lam • (z - x)) = fun z => (lam • ContinuousLinearMap.id ℝ R3) z + -(lam • x) := by
      ext z; simp [sub_eq_add_neg]
    rw [h1]; exact (lam • ContinuousLinearMap.id ℝ R3).hasFDerivAt.add_const _
  have hcomp : HasFDerivAt (fun z : R3 => c * f (lam • (z - x)))
      (c • ((fderiv ℝ f (lam • (y - x))).comp (lam • ContinuousLinearMap.id ℝ R3))) y :=
    ((hf (lam • (y - x))).hasFDerivAt.comp y haff).const_mul c
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    map_smul, Complex.real_smul, smul_eq_mul]; ring

lemma laplacian_rescale_translate {f : R3 → ℂ} (hf : ContDiff ℝ ∞ f) (c : ℂ) (lam : ℝ) (x y : R3) :
    Δ (fun z : R3 => c * f (lam • (z - x))) y = c * ((lam ^ 2 : ℝ) : ℂ) * Δ f (lam • (y - x)) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : ∀ (g : R3 → ℂ), ContDiff ℝ ∞ g → ∀ z : R3,
      iteratedFDeriv ℝ 2 g z ![b k, b k] = fderiv ℝ (fun w => fderiv ℝ g w (b k)) z (b k) := fun g hg z => by
    have hfd : fderiv ℝ (fun w => fderiv ℝ g w (b k)) z =
        (ContinuousLinearMap.apply ℝ ℂ (b k)).comp (fderiv ℝ (fderiv ℝ g) z) := by
      have h := (ContinuousLinearMap.apply ℝ ℂ (b k)).hasFDerivAt.comp z
        ((hg.fderiv_right (m := 1) (by change (((1 + 1 : ℕ∞)) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞); exact WithTop.coe_le_coe.mpr le_top)).differentiable one_ne_zero z).hasFDerivAt
      exact h.fderiv
    rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      iteratedFDeriv_two_apply]; rfl
  have hcd_sc : ContDiff ℝ ∞ (fun z : R3 => c * f (lam • (z - x))) :=
    contDiff_const.mul (hf.comp ((contDiff_id.sub contDiff_const).const_smul lam))
  rw [h1 _ hcd_sc y, h1 f hf (lam • (y - x))]
  have heq : (fun w : R3 => fderiv ℝ (fun z : R3 => c * f (lam • (z - x))) w (b k)) =
      fun w => (c * (lam : ℂ)) * fderiv ℝ f (lam • (w - x)) (b k) := by
    ext w; exact fderiv_rescale_translate_dir (hf.differentiable (by simp)) c lam x w (b k)
  rw [heq]
  have hdiff_df : Differentiable ℝ (fun w : R3 => fderiv ℝ f w (b k)) :=
    ((ContinuousLinearMap.apply ℝ ℂ (b k)).differentiable.comp
      ((hf.fderiv_right (m := 1) (by change (((1 + 1 : ℕ∞)) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞); exact WithTop.coe_le_coe.mpr le_top)).differentiable one_ne_zero))
  rw [fderiv_rescale_translate_dir hdiff_df (c * (lam : ℂ)) lam x y (b k)]
  simp only [Complex.ofReal_pow]; ring

lemma res_rescale_eq_zero {v : ℝ → R3 → ℂ} (hv_cd : ContDiff ℝ ∞ (uncurry v))
    (hv_pde : ∀ t y, Complex.I * deriv (fun r => v r y) t + Δ (v t) y - ((‖v t y‖ ^ 4 : ℝ) : ℂ) * v t y = 0)
    {lam : ℝ} (hlam : 0 < lam) (t₀ τ : ℝ) (x : R3) (t : ℝ) (y : R3) :
    let w : ℝ → R3 → ℂ := fun r z => ((Real.sqrt lam : ℝ) : ℂ) * v (lam ^ 2 * (r - t₀ - τ)) (lam • (z - x))
    Complex.I * deriv (fun r => w r y) t + Δ (w t) y - ((‖w t y‖ ^ 4 : ℝ) : ℂ) * w t y = 0 := by
  intro w
  set s : ℝ := lam ^ 2 * (t - t₀ - τ)
  set z : R3 := lam • (y - x)
  have hgt : Differentiable ℝ (fun r : ℝ => v r z) :=
    (hv_cd.differentiable (by simp)).comp (differentiable_id.prodMk (differentiable_const z))
  have hdt : deriv (fun r => w r y) t = ((Real.sqrt lam : ℝ) : ℂ) * ((lam ^ 2 : ℝ) : ℂ) * deriv (fun r => v r z) s := by
    have heq : (fun r : ℝ => w r y) = fun r => ((Real.sqrt lam : ℝ) : ℂ) * v (lam ^ 2 * (r - (t₀ + τ))) z := by
      ext r; dsimp only [w, z]; congr 2; ring
    rw [heq, deriv_rescale_shift hgt ((Real.sqrt lam : ℝ) : ℂ) (lam ^ 2) (t₀ + τ) t]
    have hs : lam ^ 2 * (t - (t₀ + τ)) = s := by dsimp only [s]; ring
    rw [hs]
  have hcd_s : ContDiff ℝ ∞ (v s) := hv_cd.comp (contDiff_const.prodMk contDiff_id)
  have hlap : Δ (w t) y = ((Real.sqrt lam : ℝ) : ℂ) * ((lam ^ 2 : ℝ) : ℂ) * Δ (v s) z :=
    laplacian_rescale_translate hcd_s ((Real.sqrt lam : ℝ) : ℂ) lam x y
  have hnl : ((‖w t y‖ ^ 4 : ℝ) : ℂ) * w t y =
      ((Real.sqrt lam : ℝ) : ℂ) * ((lam ^ 2 : ℝ) : ℂ) * (((‖v s z‖ ^ 4 : ℝ) : ℂ) * v s z) := by
    dsimp only [w, s, z]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hlam), mul_pow]
    have hsq : Real.sqrt lam ^ 4 = lam ^ 2 := by
      calc Real.sqrt lam ^ 4 = (Real.sqrt lam ^ 2) ^ 2 := by ring
        _ = lam ^ 2 := by rw [Real.sq_sqrt hlam.le]
    rw [hsq, Complex.ofReal_mul]; ring
  rw [hdt, hlap, hnl]
  have hfac : Complex.I * (((Real.sqrt lam : ℝ) : ℂ) * ((lam ^ 2 : ℝ) : ℂ) * deriv (fun r => v r z) s) +
      ((Real.sqrt lam : ℝ) : ℂ) * ((lam ^ 2 : ℝ) : ℂ) * Δ (v s) z -
      ((Real.sqrt lam : ℝ) : ℂ) * ((lam ^ 2 : ℝ) : ℂ) * (((‖v s z‖ ^ 4 : ℝ) : ℂ) * v s z) =
      ((Real.sqrt lam : ℝ) : ℂ) * ((lam ^ 2 : ℝ) : ℂ) *
        (Complex.I * deriv (fun r => v r z) s + Δ (v s) z - ((‖v s z‖ ^ 4 : ℝ) : ℂ) * v s z) := by ring
  rw [hfac, hv_pde s z, mul_zero]

lemma complex_quintic_eq (z : ℂ) : ((‖z‖ ^ 4 : ℝ) : ℂ) * z = z ^ 3 * (star z) ^ 2 := by
  have h2 : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h4 : ((‖z‖ ^ 4 : ℝ) : ℂ) = (z * star z) ^ 2 := by
    rw [show (‖z‖ ^ 4 : ℝ) = (‖z‖ ^ 2) ^ 2 by ring, Complex.ofReal_pow, h2]
  rw [h4]; ring

lemma fderiv_quintic_eq {f : R3 → ℂ} (hf : Differentiable ℝ f) (y v : R3) :
    fderiv ℝ (fun z : R3 => ((‖f z‖ ^ 4 : ℝ) : ℂ) * f z) y v =
      3 * (f y) ^ 2 * (star (f y)) ^ 2 * fderiv ℝ f y v +
        2 * (f y) ^ 3 * star (f y) * star (fderiv ℝ f y v) := by
  have heq : (fun z : R3 => ((‖f z‖ ^ 4 : ℝ) : ℂ) * f z) = fun z => (f z) ^ 3 * (star (f z)) ^ 2 :=
    funext fun z => complex_quintic_eq (f z)
  rw [heq]
  have hf1 : HasFDerivAt f (fderiv ℝ f y) y := (hf y).hasFDerivAt
  have hf_bar : HasFDerivAt (fun z => star (f z)) (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ f y)) y := by
    have h := Complex.conjCLE.hasFDerivAt.comp y hf1
    exact h
  have hp3 : HasFDerivAt (fun z => (f z) ^ 3) (((3 : ℕ) • (f y) ^ 2) • fderiv ℝ f y) y := hf1.pow 3
  have hp2 : HasFDerivAt (fun z => (star (f z)) ^ 2) (((2 : ℕ) • (star (f y)) ^ 1) • (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ f y))) y :=
    hf_bar.pow 2
  have hmul := hp3.mul hp2
  change fderiv ℝ ((fun z => (f z) ^ 3) * (fun z => (star (f z)) ^ 2)) y v = _
  rw [hmul.fderiv]
  have hcj : ∀ z : ℂ, Complex.conjCLE.toContinuousLinearMap z = star z := fun _ => rfl
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    nsmul_eq_mul, pow_one, smul_eq_mul, hcj]
  ring

lemma complex_quartic_diff_bound (A B : ℂ) :
    ‖(A + B) ^ 2 * (star (A + B)) ^ 2 - A ^ 2 * (star A) ^ 2‖ ≤ 32 * (‖A‖ ^ 3 * ‖B‖ + ‖B‖ ^ 4) ∧
    ‖(A + B) ^ 3 * star (A + B) - A ^ 3 * star A‖ ≤ 32 * (‖A‖ ^ 3 * ‖B‖ + ‖B‖ ^ 4) := by
  have hmon : ∀ k : ℕ, k ≤ 3 → ‖A‖ ^ k * ‖B‖ ^ (4 - k) ≤ ‖A‖ ^ 3 * ‖B‖ + ‖B‖ ^ 4 := fun k hk => by
    rcases le_total ‖A‖ ‖B‖ with hle | hge
    · have h1 : ‖A‖ ^ k * ‖B‖ ^ (4 - k) ≤ ‖B‖ ^ k * ‖B‖ ^ (4 - k) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hle k) (by positivity)
      rw [← pow_add, Nat.add_sub_of_le (by omega)] at h1
      linarith only [h1, show (0 : ℝ) ≤ ‖A‖ ^ 3 * ‖B‖ by positivity]
    · have h1 : ‖A‖ ^ k * ‖B‖ ^ (4 - k) = ‖A‖ ^ k * ‖B‖ ^ (3 - k) * ‖B‖ := by
        have : 4 - k = (3 - k) + 1 := by omega
        rw [this, pow_succ]; ring
      rw [h1]
      have h2 : ‖A‖ ^ k * ‖B‖ ^ (3 - k) ≤ ‖A‖ ^ k * ‖A‖ ^ (3 - k) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hge (3 - k)) (by positivity)
      rw [← pow_add, Nat.add_sub_of_le hk] at h2
      have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg B)
      linarith only [h3, show (0 : ℝ) ≤ ‖B‖ ^ 4 by positivity]
  have hm3 : ‖A‖ ^ 3 * ‖B‖ ≤ ‖A‖ ^ 3 * ‖B‖ + ‖B‖ ^ 4 := by linarith [pow_nonneg (norm_nonneg B) 4]
  have hm2 : ‖A‖ ^ 2 * ‖B‖ ^ 2 ≤ ‖A‖ ^ 3 * ‖B‖ + ‖B‖ ^ 4 := hmon 2 (by norm_num)
  have hm1 : ‖A‖ * ‖B‖ ^ 3 ≤ ‖A‖ ^ 3 * ‖B‖ + ‖B‖ ^ 4 := by simpa using hmon 1 (by norm_num)
  have hm0 : ‖B‖ ^ 4 ≤ ‖A‖ ^ 3 * ‖B‖ + ‖B‖ ^ 4 := by linarith [show (0 : ℝ) ≤ ‖A‖ ^ 3 * ‖B‖ by positivity]
  constructor
  · have hexp : (A + B) ^ 2 * (star (A + B)) ^ 2 - A ^ 2 * (star A) ^ 2 =
        2 * A ^ 2 * star A * star B + A ^ 2 * (star B) ^ 2 +
        2 * A * B * (star A) ^ 2 + 4 * A * B * star A * star B + 2 * A * B * (star B) ^ 2 +
        B ^ 2 * (star A) ^ 2 + 2 * B ^ 2 * star A * star B + B ^ 2 * (star B) ^ 2 := by
      rw [star_add]; ring
    rw [hexp]
    have hle : ‖2 * A ^ 2 * star A * star B + A ^ 2 * (star B) ^ 2 +
        2 * A * B * (star A) ^ 2 + 4 * A * B * star A * star B + 2 * A * B * (star B) ^ 2 +
        B ^ 2 * (star A) ^ 2 + 2 * B ^ 2 * star A * star B + B ^ 2 * (star B) ^ 2‖ ≤
        ‖2 * A ^ 2 * star A * star B‖ + ‖A ^ 2 * (star B) ^ 2‖ +
        ‖2 * A * B * (star A) ^ 2‖ + ‖4 * A * B * star A * star B‖ + ‖2 * A * B * (star B) ^ 2‖ +
        ‖B ^ 2 * (star A) ^ 2‖ + ‖2 * B ^ 2 * star A * star B‖ + ‖B ^ 2 * (star B) ^ 2‖ := by
      refine (norm_add_le _ _).trans ?_
      refine add_le_add ((norm_add_le _ _).trans ?_) le_rfl
      refine add_le_add ((norm_add_le _ _).trans ?_) le_rfl
      refine add_le_add ((norm_add_le _ _).trans ?_) le_rfl
      refine add_le_add ((norm_add_le _ _).trans ?_) le_rfl
      refine add_le_add ((norm_add_le _ _).trans ?_) le_rfl
      exact add_le_add (norm_add_le _ _) le_rfl
    simp only [norm_mul, norm_pow, norm_star, Complex.norm_ofNat] at hle
    have hsum : 2 * ‖A‖ ^ 2 * ‖A‖ * ‖B‖ + ‖A‖ ^ 2 * ‖B‖ ^ 2 + 2 * ‖A‖ * ‖B‖ * ‖A‖ ^ 2 +
        4 * ‖A‖ * ‖B‖ * ‖A‖ * ‖B‖ + 2 * ‖A‖ * ‖B‖ * ‖B‖ ^ 2 + ‖B‖ ^ 2 * ‖A‖ ^ 2 +
        2 * ‖B‖ ^ 2 * ‖A‖ * ‖B‖ + ‖B‖ ^ 2 * ‖B‖ ^ 2 =
        4 * (‖A‖ ^ 3 * ‖B‖) + 6 * (‖A‖ ^ 2 * ‖B‖ ^ 2) + 4 * (‖A‖ * ‖B‖ ^ 3) + ‖B‖ ^ 4 := by ring
    linarith only [hle, hsum, hm3, hm2, hm1, hm0]
  · have hexp : (A + B) ^ 3 * star (A + B) - A ^ 3 * star A =
        A ^ 3 * star B + 3 * A ^ 2 * B * star A + 3 * A ^ 2 * B * star B +
        3 * A * B ^ 2 * star A + 3 * A * B ^ 2 * star B + B ^ 3 * star A + B ^ 3 * star B := by
      rw [star_add]; ring
    rw [hexp]
    have hle : ‖A ^ 3 * star B + 3 * A ^ 2 * B * star A + 3 * A ^ 2 * B * star B +
        3 * A * B ^ 2 * star A + 3 * A * B ^ 2 * star B + B ^ 3 * star A + B ^ 3 * star B‖ ≤
        ‖A ^ 3 * star B‖ + ‖3 * A ^ 2 * B * star A‖ + ‖3 * A ^ 2 * B * star B‖ +
        ‖3 * A * B ^ 2 * star A‖ + ‖3 * A * B ^ 2 * star B‖ + ‖B ^ 3 * star A‖ + ‖B ^ 3 * star B‖ := by
      refine (norm_add_le _ _).trans ?_
      refine add_le_add ((norm_add_le _ _).trans ?_) le_rfl
      refine add_le_add ((norm_add_le _ _).trans ?_) le_rfl
      refine add_le_add ((norm_add_le _ _).trans ?_) le_rfl
      refine add_le_add ((norm_add_le _ _).trans ?_) le_rfl
      exact add_le_add (norm_add_le _ _) le_rfl
    simp only [norm_mul, norm_pow, norm_star, Complex.norm_ofNat] at hle
    have hsum : ‖A‖ ^ 3 * ‖B‖ + 3 * ‖A‖ ^ 2 * ‖B‖ * ‖A‖ + 3 * ‖A‖ ^ 2 * ‖B‖ * ‖B‖ +
        3 * ‖A‖ * ‖B‖ ^ 2 * ‖A‖ + 3 * ‖A‖ * ‖B‖ ^ 2 * ‖B‖ + ‖B‖ ^ 3 * ‖A‖ + ‖B‖ ^ 3 * ‖B‖ =
        4 * (‖A‖ ^ 3 * ‖B‖) + 6 * (‖A‖ ^ 2 * ‖B‖ ^ 2) + 4 * (‖A‖ * ‖B‖ ^ 3) + ‖B‖ ^ 4 := by ring
    linarith only [hle, hsum, hm3, hm2, hm1, hm0]

lemma norm_add_pow10_cross_le (a b : ℂ) :
    ‖a + b‖ ^ 10 ≤ ‖a‖ ^ 10 + ‖b‖ ^ 10 + 2000 * (‖a‖ ^ 9 * ‖b‖ + ‖a‖ * ‖b‖ ^ 9) := by
  have htri : ‖a + b‖ ^ 10 ≤ (‖a‖ + ‖b‖) ^ 10 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 10
  have hmon : ∀ k : ℕ, 1 ≤ k → k ≤ 9 → ‖a‖ ^ k * ‖b‖ ^ (10 - k) ≤ ‖a‖ ^ 9 * ‖b‖ + ‖a‖ * ‖b‖ ^ 9 := fun k hk1 hk9 => by
    rcases le_total ‖a‖ ‖b‖ with hle | hge
    · have heq : ‖a‖ ^ k * ‖b‖ ^ (10 - k) = ‖a‖ * (‖a‖ ^ (k - 1) * ‖b‖ ^ (10 - k)) := by
        have : k = (k - 1) + 1 := by omega
        conv_lhs => arg 1; rw [this, pow_succ]
        ring
      rw [heq]
      have h1 : ‖a‖ ^ (k - 1) * ‖b‖ ^ (10 - k) ≤ ‖b‖ ^ (k - 1) * ‖b‖ ^ (10 - k) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hle (k - 1)) (by positivity)
      rw [← pow_add, show (k - 1) + (10 - k) = 9 by omega] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg a)
      linarith only [h2, show (0 : ℝ) ≤ ‖a‖ ^ 9 * ‖b‖ by positivity]
    · have heq : ‖a‖ ^ k * ‖b‖ ^ (10 - k) = (‖a‖ ^ k * ‖b‖ ^ (9 - k)) * ‖b‖ := by
        have : 10 - k = (9 - k) + 1 := by omega
        rw [this, pow_succ]; ring
      rw [heq]
      have h1 : ‖a‖ ^ k * ‖b‖ ^ (9 - k) ≤ ‖a‖ ^ k * ‖a‖ ^ (9 - k) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hge (9 - k)) (by positivity)
      rw [← pow_add, Nat.add_sub_of_le hk9] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg b)
      linarith only [h2, show (0 : ℝ) ≤ ‖a‖ * ‖b‖ ^ 9 by positivity]
  have hexp : (‖a‖ + ‖b‖) ^ 10 = ‖a‖ ^ 10 + ‖b‖ ^ 10 +
      10 * (‖a‖ ^ 9 * ‖b‖) + 45 * (‖a‖ ^ 8 * ‖b‖ ^ 2) + 120 * (‖a‖ ^ 7 * ‖b‖ ^ 3) +
      210 * (‖a‖ ^ 6 * ‖b‖ ^ 4) + 252 * (‖a‖ ^ 5 * ‖b‖ ^ 5) + 210 * (‖a‖ ^ 4 * ‖b‖ ^ 6) +
      120 * (‖a‖ ^ 3 * ‖b‖ ^ 7) + 45 * (‖a‖ ^ 2 * ‖b‖ ^ 8) + 10 * (‖a‖ * ‖b‖ ^ 9) := by ring
  have m8 := hmon 8 (by norm_num) (by norm_num)
  have m7 := hmon 7 (by norm_num) (by norm_num)
  have m6 := hmon 6 (by norm_num) (by norm_num)
  have m5 := hmon 5 (by norm_num) (by norm_num)
  have m4 := hmon 4 (by norm_num) (by norm_num)
  have m3 := hmon 3 (by norm_num) (by norm_num)
  have m2 := hmon 2 (by norm_num) (by norm_num)
  norm_num at m8 m7 m6 m5 m4 m3 m2
  linarith only [htri, hexp, m8, m7, m6, m5, m4, m3, m2,
    show (0 : ℝ) ≤ ‖a‖ ^ 9 * ‖b‖ by positivity, show (0 : ℝ) ≤ ‖a‖ * ‖b‖ ^ 9 by positivity]

lemma norm_sum_pow10_cross_le {J : ℕ} (a : Fin J → ℂ) :
    ‖∑ j : Fin J, a j‖ ^ 10 ≤ (∑ j : Fin J, ‖a j‖ ^ 10) +
      2000 * ((J : ℝ) ^ 8 + 1) * ∑ j : Fin J, ∑ i ∈ Finset.univ.erase j,
        (‖a j‖ ^ 9 * ‖a i‖ + ‖a j‖ * ‖a i‖ ^ 9) := by
  classical
  have hgen : ∀ s : Finset (Fin J),
      ‖∑ j ∈ s, a j‖ ^ 10 ≤ (∑ j ∈ s, ‖a j‖ ^ 10) +
        2000 * ((s.card : ℝ) ^ 8 + 1) * ∑ j ∈ s, ∑ i ∈ s.erase j,
          (‖a j‖ ^ 9 * ‖a i‖ + ‖a j‖ * ‖a i‖ ^ 9) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons b t hbt ih =>
      rw [Finset.sum_cons, Finset.sum_cons, Finset.card_cons]
      have hc := norm_add_pow10_cross_le (a b) (∑ j ∈ t, a j)
      have ht_le : ‖∑ j ∈ t, a j‖ ≤ ∑ j ∈ t, ‖a j‖ := norm_sum_le t a
      have ht9 : ‖∑ j ∈ t, a j‖ ^ 9 ≤ (t.card : ℝ) ^ 8 * ∑ j ∈ t, ‖a j‖ ^ 9 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) ht_le 9
        have h2 := finset_sum_pow_le t (f := fun j => ‖a j‖) (fun _ _ => norm_nonneg _) (m := 9) (by norm_num)
        exact h1.trans h2
      have hterm1 : ‖a b‖ ^ 9 * ‖∑ j ∈ t, a j‖ ≤ ∑ j ∈ t, ‖a b‖ ^ 9 * ‖a j‖ := by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left ht_le (by positivity)
      have hterm2 : ‖a b‖ * ‖∑ j ∈ t, a j‖ ^ 9 ≤ (t.card : ℝ) ^ 8 * ∑ j ∈ t, ‖a b‖ * ‖a j‖ ^ 9 := by
        rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((t.card : ℝ) ^ 8), mul_assoc]
        exact mul_le_mul_of_nonneg_left ht9 (norm_nonneg _)
      have hcard_le : (t.card : ℝ) ^ 8 + 1 ≤ ((t.card + 1 : ℕ) : ℝ) ^ 8 + 1 := by
        have : (t.card : ℝ) ≤ ((t.card + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ t.card
        have := pow_le_pow_left₀ (Nat.cast_nonneg _) this 8
        linarith
      have hsum_t : ∑ j ∈ Finset.cons b t hbt, ∑ i ∈ (Finset.cons b t hbt).erase j,
          (‖a j‖ ^ 9 * ‖a i‖ + ‖a j‖ * ‖a i‖ ^ 9) ≥
          (∑ i ∈ t, (‖a b‖ ^ 9 * ‖a i‖ + ‖a b‖ * ‖a i‖ ^ 9)) +
          ∑ j ∈ t, ∑ i ∈ t.erase j, (‖a j‖ ^ 9 * ‖a i‖ + ‖a j‖ * ‖a i‖ ^ 9) := by
        rw [Finset.sum_cons]
        -- Wait: (cons b t).erase b = t!
        have he1 : (Finset.cons b t hbt).erase b = t := by
          ext x; simp only [Finset.mem_erase, Finset.mem_cons]
          exact ⟨fun ⟨hne, h⟩ => h.resolve_left hne, fun hx => ⟨fun h => hbt (h ▸ hx), Or.inr hx⟩⟩
        rw [he1]
        refine add_le_add le_rfl (Finset.sum_le_sum fun j hj => Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
        intro x hx; rw [Finset.mem_erase] at hx ⊢
        exact ⟨hx.1, Finset.mem_cons_of_mem hx.2⟩
      have h1_nn : 0 ≤ ∑ j ∈ t, ‖a b‖ ^ 9 * ‖a j‖ := Finset.sum_nonneg fun _ _ => by positivity
      have h2_nn : 0 ≤ ∑ j ∈ t, ‖a b‖ * ‖a j‖ ^ 9 := Finset.sum_nonneg fun _ _ => by positivity
      have h3_nn : 0 ≤ ∑ j ∈ t, ∑ i ∈ t.erase j, (‖a j‖ ^ 9 * ‖a i‖ + ‖a j‖ * ‖a i‖ ^ 9) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
      have hstep : 2000 * (‖a b‖ ^ 9 * ‖∑ j ∈ t, a j‖ + ‖a b‖ * ‖∑ j ∈ t, a j‖ ^ 9) ≤
          2000 * (((t.card + 1 : ℕ) : ℝ) ^ 8 + 1) * ∑ i ∈ t, (‖a b‖ ^ 9 * ‖a i‖ + ‖a b‖ * ‖a i‖ ^ 9) := by
        rw [Finset.sum_add_distrib]
        have ht8 : (t.card : ℝ) ^ 8 ≤ ((t.card + 1 : ℕ) : ℝ) ^ 8 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_succ t.card) 8
        nlinarith [hterm1, hterm2, h1_nn, h2_nn, ht8, show (0 : ℝ) ≤ (t.card : ℝ) ^ 8 by positivity]
      have hih_up : 2000 * ((t.card : ℝ) ^ 8 + 1) * ∑ j ∈ t, ∑ i ∈ t.erase j, (‖a j‖ ^ 9 * ‖a i‖ + ‖a j‖ * ‖a i‖ ^ 9) ≤
          2000 * (((t.card + 1 : ℕ) : ℝ) ^ 8 + 1) * ∑ j ∈ t, ∑ i ∈ t.erase j, (‖a j‖ ^ 9 * ‖a i‖ + ‖a j‖ * ‖a i‖ ^ 9) :=
        mul_le_mul_of_nonneg_right (by linarith) h3_nn
      have hcomb := mul_le_mul_of_nonneg_left hsum_t (by positivity : 0 ≤ 2000 * (((t.card + 1 : ℕ) : ℝ) ^ 8 + 1))
      linarith only [hc, ih, hstep, hih_up, hcomb]
  have h := hgen Finset.univ
  simpa only [Finset.card_univ, Fintype.card_fin] using h

-- ============================================================================

-- Section: C0H1 Rescaling, Spacetime Lintegral Decoupling, and Main Theorem
-- ============================================================================

noncomputable abbrev μST : Measure (ℝ × R3) := (volume : Measure ℝ).prod (volume : Measure R3)

lemma lintegral_comp_smul_R3 (f : R3 → ℝ≥0∞) {lam : ℝ} (hlam : 0 < lam) :
    ∫⁻ y : R3, f (lam • y) = ENNReal.ofReal (lam ^ 3)⁻¹ * ∫⁻ z : R3, f z := by
  let e : R3 ≃ᵐ R3 := (Homeomorph.smul (isUnit_iff_ne_zero.2 hlam.ne').unit).toMeasurableEquiv
  have h1 : (∫⁻ y : R3, f (lam • y)) = ∫⁻ z : R3, f z ∂Measure.map (fun y : R3 => lam • y) volume :=
    (lintegral_map_equiv f e).symm
  rw [h1, Measure.map_addHaar_smul (volume : Measure R3) hlam.ne', lintegral_smul_measure, smul_eq_mul,
    finrank_R3_lp, abs_of_pos (inv_pos.mpr (pow_pos hlam 3))]

lemma lintegral_comp_sub_R3 (f : R3 → ℝ≥0∞) (x : R3) :
    ∫⁻ y : R3, f (y - x) = ∫⁻ z : R3, f z :=
  lintegral_sub_right_eq_self f x

lemma lintegral_comp_mul_R (f : ℝ → ℝ≥0∞) {a : ℝ} (ha : 0 < a) :
    ∫⁻ t : ℝ, f (a * t) = ENNReal.ofReal a⁻¹ * ∫⁻ s : ℝ, f s := by
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.smul (isUnit_iff_ne_zero.2 ha.ne').unit).toMeasurableEquiv
  have h1 : (∫⁻ t : ℝ, f (a * t)) = ∫⁻ s : ℝ, f s ∂Measure.map (fun t : ℝ => a • t) volume :=
    (lintegral_map_equiv f e).symm
  rw [h1, Measure.map_addHaar_smul (volume : Measure ℝ) ha.ne', lintegral_smul_measure, smul_eq_mul,
    Module.finrank_self, pow_one, abs_of_pos (inv_pos.mpr ha)]

lemma lintegral_spacetime_rescale (f : ℝ × R3 → ℝ≥0∞) (hf : Measurable f)
    {lam : ℝ} (hlam : 0 < lam) (t₀ τ : ℝ) (x : R3) :
    ∫⁻ p : ℝ × R3, ENNReal.ofReal (lam ^ 5) * f (lam ^ 2 * (p.1 - t₀ - τ), lam • (p.2 - x)) ∂μST =
      ∫⁻ q : ℝ × R3, f q ∂μST := by
  have hm : Measurable (fun p : ℝ × R3 => ENNReal.ofReal (lam ^ 5) * f (lam ^ 2 * (p.1 - t₀ - τ), lam • (p.2 - x))) :=
    measurable_const.mul (hf.comp (((measurable_const.mul ((measurable_fst.sub measurable_const).sub measurable_const))).prodMk
      ((measurable_snd.sub measurable_const).const_smul lam)))
  rw [lintegral_prod _ hm.aemeasurable, lintegral_prod _ hf.aemeasurable]
  have hinner : ∀ t : ℝ,
      ∫⁻ y : R3, ENNReal.ofReal (lam ^ 5) * f (lam ^ 2 * (t - t₀ - τ), lam • (y - x)) =
        ENNReal.ofReal (lam ^ 2) * ∫⁻ z : R3, f (lam ^ 2 * (t - t₀ - τ), z) := fun t => by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hshift := lintegral_comp_sub_R3 (fun y : R3 => f (lam ^ 2 * (t - t₀ - τ), lam • y)) x
    rw [hshift, lintegral_comp_smul_R3 (fun z => f (lam ^ 2 * (t - t₀ - τ), z)) hlam, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    have hp : lam ^ 5 * (lam ^ 3)⁻¹ = lam ^ 2 := by field_simp [hlam.ne']
    rw [hp]
  simp_rw [hinner]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hshift_t : ∫⁻ t : ℝ, (∫⁻ z : R3, f (lam ^ 2 * (t - t₀ - τ), z)) =
      ∫⁻ t : ℝ, (∫⁻ z : R3, f (lam ^ 2 * t, z)) := by
    have heq : (fun t : ℝ => ∫⁻ z : R3, f (lam ^ 2 * (t - t₀ - τ), z)) =
        fun t => ∫⁻ z : R3, f (lam ^ 2 * (t - (t₀ + τ)), z) := by
      ext t; congr 1; ext z; congr 2; ring
    rw [heq]
    exact lintegral_sub_right_eq_self (fun t => ∫⁻ z : R3, f (lam ^ 2 * t, z)) (t₀ + τ)
  rw [hshift_t, lintegral_comp_mul_R (fun s : ℝ => ∫⁻ z : R3, f (s, z)) (sq_pos_of_pos hlam),
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (pow_ne_zero 2 hlam.ne'),
    ENNReal.ofReal_one, one_mul]

lemma integral_spacetime_rescale (f : ℝ × R3 → ℝ) (hf_m : Measurable f) (hf_nn : ∀ q, 0 ≤ f q)
    (hf_int : Integrable f μST) {lam : ℝ} (hlam : 0 < lam) (t₀ τ : ℝ) (x : R3) :
    Integrable (fun p : ℝ × R3 => lam ^ 5 * f (lam ^ 2 * (p.1 - t₀ - τ), lam • (p.2 - x))) μST ∧
    ∫ p : ℝ × R3, lam ^ 5 * f (lam ^ 2 * (p.1 - t₀ - τ), lam • (p.2 - x)) ∂μST = ∫ q : ℝ × R3, f q ∂μST := by
  let g : ℝ × R3 → ℝ := fun p => lam ^ 5 * f (lam ^ 2 * (p.1 - t₀ - τ), lam • (p.2 - x))
  have hg_m : Measurable g :=
    measurable_const.mul (hf_m.comp (((measurable_const.mul ((measurable_fst.sub measurable_const).sub measurable_const))).prodMk
      ((measurable_snd.sub measurable_const).const_smul lam)))
  have hg_nn : ∀ p, 0 ≤ g p := fun p => mul_nonneg (by positivity) (hf_nn _)
  have hlint : ∫⁻ p : ℝ × R3, ENNReal.ofReal (g p) ∂μST = ∫⁻ q : ℝ × R3, ENNReal.ofReal (f q) ∂μST := by
    have hpt : (fun p : ℝ × R3 => ENNReal.ofReal (g p)) =
        fun p => ENNReal.ofReal (lam ^ 5) * ENNReal.ofReal (f (lam ^ 2 * (p.1 - t₀ - τ), lam • (p.2 - x))) := by
      ext p; exact ENNReal.ofReal_mul (by positivity)
    rw [hpt]
    exact lintegral_spacetime_rescale (fun q => ENNReal.ofReal (f q)) hf_m.ennreal_ofReal hlam t₀ τ x
  have hg_int : Integrable g μST := by
    refine ⟨hg_m.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (of_forall hg_nn), hlint]
    exact (hasFiniteIntegral_iff_ofReal (of_forall hf_nn)).mp hf_int.hasFiniteIntegral
  refine ⟨hg_int, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (of_forall hg_nn) hg_m.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (of_forall hf_nn) hf_m.aestronglyMeasurable, hlint]

-- C0H1 rescaling: exact L^2 isometry on Lp (R3 →L[ℝ] ℂ) 2 volume
lemma c0h1_rescale_translate {v : ℝ → R3 → ℂ} (hv_cd : ContDiff ℝ ∞ (uncurry v))
    (hc0 : ∃ w : C(ℝ, R3 →₂[volume] R3 →L[ℝ] ℂ), ∀ t, ∀ᵐ y, fderiv ℝ (v t) y = w t y)
    {lam : ℝ} (hlam : 0 < lam) (t₀ τ : ℝ) (x : R3) :
    let vs : ℝ → R3 → ℂ := fun t y => ((Real.sqrt lam : ℝ) : ℂ) * v (lam ^ 2 * (t - t₀ - τ)) (lam • (y - x))
    ∃ W : C(ℝ, R3 →₂[volume] R3 →L[ℝ] ℂ), ∀ t, ∀ᵐ y, fderiv ℝ (vs t) y = W t y := by
  intro vs
  obtain ⟨w, hw⟩ := hc0
  let E := R3 →L[ℝ] ℂ
  let c : ℂ := ((Real.sqrt lam : ℝ) : ℂ) * (lam : ℂ)
  have hc_norm : ‖c‖ = Real.sqrt (lam ^ 3) := by
    dsimp only [c]
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.mpr hlam), abs_of_pos hlam]
    rw [show lam ^ 3 = lam * lam ^ 2 by ring, Real.sqrt_mul hlam.le, Real.sqrt_sq hlam.le]
  have hmem_T : ∀ f : Lp E 2 (volume : Measure R3),
      MemLp (fun y : R3 => c • (f : R3 → E) (lam • (y - x))) 2 (volume : Measure R3) := fun f => by
    have hf_ae : AEStronglyMeasurable (f : R3 → E) volume := Lp.aestronglyMeasurable f
    have hcomp_ae : AEStronglyMeasurable (fun y : R3 => c • (f : R3 → E) (lam • (y - x))) volume := by
      have hmp1 : Measure.QuasiMeasurePreserving (fun y : R3 => y - x) volume volume :=
        (measurePreserving_sub_right volume x).quasiMeasurePreserving
      have hmp2 : Measure.QuasiMeasurePreserving (fun y : R3 => lam • y) volume volume := by
        refine ⟨(continuous_id.const_smul lam).measurable, ?_⟩
        rw [Measure.map_addHaar_smul (volume : Measure R3) hlam.ne']
        exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
      exact (hf_ae.comp_quasiMeasurePreserving (hmp2.comp hmp1)).const_smul c
    refine ⟨hcomp_ae, ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2]
    have hpt : (fun y : R3 => ‖c • (f : R3 → E) (lam • (y - x))‖ₑ ^ (2 : ℝ)) =
        fun y => ENNReal.ofReal (lam ^ 3) * ‖(f : R3 → E) (lam • (y - x))‖ₑ ^ (2 : ℝ) := by
      ext y
      rw [enorm_smul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      have hcn : ‖c‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (lam ^ 3) := by
        rw [← ofReal_norm, hc_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2,
          Real.sq_sqrt (by positivity)]
      rw [hcn]
    rw [hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_comp_sub_R3 (fun y : R3 => ‖(f : R3 → E) (lam • y)‖ₑ ^ (2 : ℝ)) x,
      lintegral_comp_smul_R3 (fun z : R3 => ‖(f : R3 → E) z‖ₑ ^ (2 : ℝ)) hlam,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (pow_ne_zero 3 hlam.ne'),
      ENNReal.ofReal_one, one_mul]
    have hlt := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)).mp (Lp.eLpNorm_lt_top f)
    rwa [h2] at hlt
  let T : Lp E 2 (volume : Measure R3) → Lp E 2 (volume : Measure R3) := fun f =>
    (hmem_T f).toLp (fun y : R3 => c • (f : R3 → E) (lam • (y - x)))
  have hT_iso : Isometry T := by
    refine Isometry.of_dist_eq fun f g => ?_
    rw [dist_eq_norm, dist_eq_norm, Lp.norm_def, Lp.norm_def]
    congr 1
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num),
      eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2]; congr 1
    have hae : ∀ᵐ y : R3 ∂volume,
        ‖((T f - T g : Lp E 2 volume) : R3 → E) y‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal (lam ^ 3) * ‖((f - g : Lp E 2 volume) : R3 → E) (lam • (y - x))‖ₑ ^ (2 : ℝ) := by
      have hmp1 : Measure.QuasiMeasurePreserving (fun y : R3 => y - x) volume volume :=
        (measurePreserving_sub_right volume x).quasiMeasurePreserving
      have hmp2 : Measure.QuasiMeasurePreserving (fun y : R3 => lam • y) volume volume := by
        refine ⟨(continuous_id.const_smul lam).measurable, ?_⟩
        rw [Measure.map_addHaar_smul (volume : Measure R3) hlam.ne']
        exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
      have hsub_fg : ∀ᵐ y : R3 ∂volume, ((f - g : Lp E 2 volume) : R3 → E) (lam • (y - x)) =
          (f : R3 → E) (lam • (y - x)) - (g : R3 → E) (lam • (y - x)) :=
        (hmp2.comp hmp1).ae (Lp.coeFn_sub f g)
      filter_upwards [Lp.coeFn_sub (T f) (T g), (hmem_T f).coeFn_toLp, (hmem_T g).coeFn_toLp, hsub_fg] with y h1 h2f h2g h3
      have hss : c • (f : R3 → E) (lam • (y - x)) - c • (g : R3 → E) (lam • (y - x)) =
          c • ((f : R3 → E) (lam • (y - x)) - (g : R3 → E) (lam • (y - x))) := by
        dsimp only [E]; exact (smul_sub _ _ _).symm
      rw [h1, Pi.sub_apply, h2f, h2g, h3, hss, enorm_smul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      have hcn : ‖c‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (lam ^ 3) := by
        rw [← ofReal_norm, hc_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2,
          Real.sq_sqrt (by positivity)]
      rw [hcn]
    rw [lintegral_congr_ae hae, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_comp_sub_R3 (fun y : R3 => ‖((f - g : Lp E 2 volume) : R3 → E) (lam • y)‖ₑ ^ (2 : ℝ)) x,
      lintegral_comp_smul_R3 (fun z : R3 => ‖((f - g : Lp E 2 volume) : R3 → E) z‖ₑ ^ (2 : ℝ)) hlam,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (pow_ne_zero 3 hlam.ne'),
      ENNReal.ofReal_one, one_mul]
  let W : C(ℝ, Lp E 2 (volume : Measure R3)) :=
    ⟨fun t => T (w (lam ^ 2 * (t - t₀ - τ))),
      hT_iso.continuous.comp (w.continuous.comp (continuous_const.mul ((continuous_id.sub continuous_const).sub continuous_const)))⟩
  refine ⟨W, fun t => ?_⟩
  set s : ℝ := lam ^ 2 * (t - t₀ - τ)
  have hmp1 : Measure.QuasiMeasurePreserving (fun y : R3 => y - x) volume volume :=
    (measurePreserving_sub_right volume x).quasiMeasurePreserving
  have hmp2 : Measure.QuasiMeasurePreserving (fun y : R3 => lam • y) volume volume := by
    refine ⟨(continuous_id.const_smul lam).measurable, ?_⟩
    rw [Measure.map_addHaar_smul (volume : Measure R3) hlam.ne']
    exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
  have hw_pull : ∀ᵐ y : R3 ∂volume, fderiv ℝ (v s) (lam • (y - x)) = (w s : R3 → E) (lam • (y - x)) :=
    (hmp2.comp hmp1).ae (hw s)
  filter_upwards [(hmem_T (w s)).coeFn_toLp, hw_pull] with y hy1 hy2
  change fderiv ℝ (vs t) y = (T (w s) : R3 → E) y
  rw [hy1, ← hy2]
  ext z
  have hdiff_s : Differentiable ℝ (v s) := (hv_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  rw [ContinuousLinearMap.smul_apply]
  exact fderiv_rescale_translate_dir hdiff_s ((Real.sqrt lam : ℝ) : ℂ) lam x y z

-- Unified spacetime compact-box decoupling lemma!
set_option maxHeartbeats 800000 in
lemma spacetime_orth_prod_tendsto_zero (F G : ℝ × R3 → ℝ)
    (hFc : Continuous F) (hGc : Continuous G)
    (hFnn : ∀ q, 0 ≤ F q) (hGnn : ∀ q, 0 ≤ G q)
    {p₁ p₂ M₁ M₂ : ℝ} (hpq : p₁.HolderConjugate p₂) (hM₁_nn : 0 ≤ M₁) (hM₂_nn : 0 ≤ M₂)
    (hF_int_le : ∫⁻ q : ℝ × R3, ENNReal.ofReal (F q ^ p₁) ∂μST ≤ ENNReal.ofReal M₁)
    (hG_int_le : ∫⁻ q : ℝ × R3, ENNReal.ofReal (G q ^ p₂) ∂μST ≤ ENNReal.ofReal M₂)
    (la₁ la₂ τ₁ τ₂ t₀ : ℕ → ℝ) (x₁ x₂ : ℕ → R3)
    (hla₁ : ∀ n, 0 < la₁ n) (hla₂ : ∀ n, 0 < la₂ n)
    (horth : OrthPair la₁ la₂ x₁ x₂ τ₁ τ₂) :
    Tendsto (fun n => ∫ p : ℝ × R3,
      (la₁ n ^ (5 / p₁) * F (la₁ n ^ 2 * (p.1 - t₀ n - τ₁ n), la₁ n • (p.2 - x₁ n))) *
      (la₂ n ^ (5 / p₂) * G (la₂ n ^ 2 * (p.1 - t₀ n - τ₂ n), la₂ n • (p.2 - x₂ n))) ∂μST) atTop (𝓝 0) := by
  have hp1_pos : 0 < p₁ := hpq.pos
  have hp2_pos : 0 < p₂ := hpq.symm.pos
  set α₁ : ℝ := 5 / p₁
  set α₂ : ℝ := 5 / p₂
  have hα₁_pos : 0 < α₁ := div_pos (by norm_num) hp1_pos
  have hα₂_pos : 0 < α₂ := div_pos (by norm_num) hp2_pos
  have hα_sum : α₁ + α₂ = 5 := by
    dsimp only [α₁, α₂]
    have hinv := hpq.inv_add_inv_eq_one
    have : 5 / p₁ + 5 / p₂ = 5 * (p₁⁻¹ + p₂⁻¹) := by ring
    rw [this, hinv, mul_one]
  -- F^p₁ and G^p₂ are integrable on μST with integrals ≤ M₁, M₂
  have hFp_m : Measurable (fun q : ℝ × R3 => F q ^ p₁) := (hFc.measurable.pow_const p₁)
  have hGp_m : Measurable (fun q : ℝ × R3 => G q ^ p₂) := (hGc.measurable.pow_const p₂)
  have hFp_int : Integrable (fun q : ℝ × R3 => F q ^ p₁) μST := by
    refine ⟨hFp_m.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (of_forall fun q => Real.rpow_nonneg (hFnn q) p₁)]
    exact lt_of_le_of_lt hF_int_le ENNReal.ofReal_lt_top
  have hGp_int : Integrable (fun q : ℝ × R3 => G q ^ p₂) μST := by
    refine ⟨hGp_m.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (of_forall fun q => Real.rpow_nonneg (hGnn q) p₂)]
    exact lt_of_le_of_lt hG_int_le ENNReal.ofReal_lt_top
  have hFp_val : ∫ q : ℝ × R3, F q ^ p₁ ∂μST ≤ M₁ := by
    rw [integral_eq_lintegral_of_nonneg_ae (of_forall fun q => Real.rpow_nonneg (hFnn q) p₁) hFp_m.aestronglyMeasurable]
    exact (ENNReal.toReal_le_toReal (lt_of_le_of_lt hF_int_le ENNReal.ofReal_lt_top).ne ENNReal.ofReal_ne_top).mpr hF_int_le |>.trans (by rw [ENNReal.toReal_ofReal hM₁_nn])
  have hGp_val : ∫ q : ℝ × R3, G q ^ p₂ ∂μST ≤ M₂ := by
    rw [integral_eq_lintegral_of_nonneg_ae (of_forall fun q => Real.rpow_nonneg (hGnn q) p₂) hGp_m.aestronglyMeasurable]
    exact (ENNReal.toReal_le_toReal (lt_of_le_of_lt hG_int_le ENNReal.ofReal_lt_top).ne ENNReal.ofReal_ne_top).mpr hG_int_le |>.trans (by rw [ENNReal.toReal_ofReal hM₂_nn])
  -- Compact box tail lemma on μST
  have hbox_tail : ∀ (H : ℝ × R3 → ℝ), (∀ q, 0 ≤ H q) → Integrable H μST → ∀ δ > (0 : ℝ),
      ∃ R : ℝ, 0 < R ∧ ∫ q in (Icc (-R) R ×ˢ Metric.closedBall (0 : R3) R)ᶜ, H q ∂μST < δ := by
    intro H hHnn hHint δ hδ
    have hlim : Tendsto (fun m : ℕ => ∫ q : ℝ × R3,
        (Icc (-(m : ℝ)) (m : ℝ) ×ˢ Metric.closedBall (0 : R3) (m : ℝ))ᶜ.indicator H q ∂μST) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _q : ℝ × R3, (0 : ℝ) ∂μST by simp]
      refine tendsto_integral_of_dominated_convergence H ?_ hHint ?_ ?_
      · intro m; exact hHint.aestronglyMeasurable.indicator (measurableSet_Icc.prod measurableSet_closedBall).compl
      · intro m; refine of_forall fun q => ?_
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => hHnn _) _)]
        exact Set.indicator_le_self' (fun q _ => hHnn q) _
      · refine of_forall fun q => tendsto_atTop_of_eventually_const (i₀ := max (Nat.ceil |q.1|) (Nat.ceil ‖q.2‖) + 1) fun m hm => ?_
        have hmem : q ∈ Icc (-(m : ℝ)) (m : ℝ) ×ˢ Metric.closedBall (0 : R3) (m : ℝ) := by
          refine ⟨?_, ?_⟩
          · have h1 : |q.1| ≤ (m : ℝ) := le_trans (Nat.le_ceil |q.1|) (by exact_mod_cast (by omega : Nat.ceil |q.1| ≤ m))
            exact abs_le.mp h1
          · rw [Metric.mem_closedBall, dist_zero_right]
            exact le_trans (Nat.le_ceil ‖q.2‖) (by exact_mod_cast (by omega : Nat.ceil ‖q.2‖ ≤ m))
        exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem) _
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨m₀, hm₀⟩ := hlim δ hδ
    refine ⟨(max m₀ 1 : ℕ), by positivity, ?_⟩
    have hm := hm₀ (max m₀ 1) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => Set.indicator_nonneg (fun _ _ => hHnn _) _),
      integral_indicator (measurableSet_Icc.prod measurableSet_closedBall).compl] at hm
    exact hm
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Choose Young parameters for both tails
  set c1 : ℝ := (ε * p₂ / (10 * (M₂ + 1))) ^ (1 / p₂)
  have hc1_pos : 0 < c1 := by positivity
  have hc1_p2 : c1 ^ p₂ / p₂ * (M₂ + 1) ≤ ε / 10 := by
    dsimp only [c1]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp2_pos.ne', Real.rpow_one]
    have hne : M₂ + 1 ≠ 0 := by linarith
    field_simp [hp2_pos.ne', hne]; linarith
  set δ1 : ℝ := ε / (6 * (c1⁻¹ ^ p₁ / p₁ + 1))
  have hδ1_pos : 0 < δ1 := by positivity
  set c2 : ℝ := (ε * p₁ / (10 * (M₁ + 1))) ^ (1 / p₁)
  have hc2_pos : 0 < c2 := by positivity
  have hc2_p1 : c2 ^ p₁ / p₁ * (M₁ + 1) ≤ ε / 10 := by
    dsimp only [c2]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp1_pos.ne', Real.rpow_one]
    have hne : M₁ + 1 ≠ 0 := by linarith
    field_simp [hp1_pos.ne', hne]; linarith
  set δ2 : ℝ := ε / (6 * (c2⁻¹ ^ p₂ / p₂ + 1))
  have hδ2_pos : 0 < δ2 := by positivity
  obtain ⟨R1, hR1_pos, hR1_tail⟩ := hbox_tail _ (fun q => Real.rpow_nonneg (hFnn q) p₁) hFp_int δ1 hδ1_pos
  obtain ⟨R2, hR2_pos, hR2_tail⟩ := hbox_tail _ (fun q => Real.rpow_nonneg (hGnn q) p₂) hGp_int δ2 hδ2_pos
  set R : ℝ := max R1 R2
  have hR_pos : 0 < R := lt_of_lt_of_le hR1_pos (le_max_left _ _)
  let KR : Set (ℝ × R3) := Icc (-R) R ×ˢ Metric.closedBall (0 : R3) R
  have hKR_m : MeasurableSet KR := measurableSet_Icc.prod measurableSet_closedBall
  have hKR_cpt : IsCompact KR := isCompact_Icc.prod (isCompact_closedBall (0 : R3) R)
  have hKR_lt : μST KR < ⊤ := by
    dsimp only [μST, KR]; rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Icc_lt_top measure_closedBall_lt_top
  have hR1_t : ∫ q in KRᶜ, F q ^ p₁ ∂μST < δ1 := by
    have hsub : KRᶜ ⊆ (Icc (-R1) R1 ×ˢ Metric.closedBall (0 : R3) R1)ᶜ :=
      Set.compl_subset_compl.mpr (Set.prod_mono (Icc_subset_Icc (by linarith [le_max_left R1 R2]) (le_max_left R1 R2))
        (Metric.closedBall_subset_closedBall (le_max_left R1 R2)))
    exact lt_of_le_of_lt (setIntegral_mono_set hFp_int.integrableOn (of_forall fun _ => Real.rpow_nonneg (hFnn _) p₁) hsub.eventuallyLE) hR1_tail
  have hR2_t : ∫ q in KRᶜ, G q ^ p₂ ∂μST < δ2 := by
    have hsub : KRᶜ ⊆ (Icc (-R2) R2 ×ˢ Metric.closedBall (0 : R3) R2)ᶜ :=
      Set.compl_subset_compl.mpr (Set.prod_mono (Icc_subset_Icc (by linarith [le_max_right R1 R2]) (le_max_right R1 R2))
        (Metric.closedBall_subset_closedBall (le_max_right R1 R2)))
    exact lt_of_le_of_lt (setIntegral_mono_set hGp_int.integrableOn (of_forall fun _ => Real.rpow_nonneg (hGnn _) p₂) hsub.eventuallyLE) hR2_tail
  -- Continuous F, G are bounded on compact KR
  obtain ⟨KF, hKF⟩ := hKR_cpt.exists_bound_of_continuousOn hFc.continuousOn
  obtain ⟨KG, hKG⟩ := hKR_cpt.exists_bound_of_continuousOn hGc.continuousOn
  set MF : ℝ := max KF 1
  set MG : ℝ := max KG 1
  have hMF_bd : ∀ q ∈ KR, F q ≤ MF := fun q hq => by
    have h := hKF q hq; rw [Real.norm_of_nonneg (hFnn q)] at h; exact h.trans (le_max_left _ _)
  have hMG_bd : ∀ q ∈ KR, G q ≤ MG := fun q hq => by
    have h := hKG q hq; rw [Real.norm_of_nonneg (hGnn q)] at h; exact h.trans (le_max_left _ _)
  set VR : ℝ := (μST KR).toReal
  have hVR_nn : 0 ≤ VR := ENNReal.toReal_nonneg
  set P_bd : ℝ := MF * MG * (VR + 1)
  have hP_pos : 0 < P_bd := by positivity
  set α_min : ℝ := min α₁ α₂
  have hαm_pos : 0 < α_min := lt_min hα₁_pos hα₂_pos
  set B : ℝ := max 1 ((4 * P_bd / ε) ^ (1 / α_min) + 1)
  have hB_ge1 : 1 ≤ B := le_max_left _ _
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos hB_ge1
  set M_orth : ℝ := 2 * B + 2 * B * (R + 1) + 2 * Real.sqrt B * (R + 1) + 1
  obtain ⟨N₀, hN₀⟩ := horth M_orth
  refine ⟨N₀, fun n hn => ?_⟩
  have hla1_p : 0 < la₁ n := hla₁ n
  have hla2_p : 0 < la₂ n := hla₂ n
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun p => mul_nonneg (mul_nonneg (Real.rpow_nonneg hla1_p.le _) (hFnn _)) (mul_nonneg (Real.rpow_nonneg hla2_p.le _) (hGnn _)))]
  let T1 : ℝ × R3 → ℝ × R3 := fun p => (la₁ n ^ 2 * (p.1 - t₀ n - τ₁ n), la₁ n • (p.2 - x₁ n))
  let T2 : ℝ × R3 → ℝ × R3 := fun p => (la₂ n ^ 2 * (p.1 - t₀ n - τ₂ n), la₂ n • (p.2 - x₂ n))
  have hT1_c : Continuous T1 := (continuous_const.mul ((continuous_fst.sub continuous_const).sub continuous_const)).prodMk
    ((continuous_snd.sub continuous_const).const_smul (la₁ n))
  have hT2_c : Continuous T2 := (continuous_const.mul ((continuous_fst.sub continuous_const).sub continuous_const)).prodMk
    ((continuous_snd.sub continuous_const).const_smul (la₂ n))
  let fn : ℝ × R3 → ℝ := fun p => la₁ n ^ α₁ * F (T1 p)
  let gn : ℝ × R3 → ℝ := fun p => la₂ n ^ α₂ * G (T2 p)
  have hfn_nn : ∀ p, 0 ≤ fn p := fun p => mul_nonneg (by positivity) (hFnn _)
  have hgn_nn : ∀ p, 0 ≤ gn p := fun p => mul_nonneg (by positivity) (hGnn _)
  have hfn_p1_eq : ∀ p, fn p ^ p₁ = la₁ n ^ 5 * F (T1 p) ^ p₁ := fun p => by
    dsimp only [fn, α₁]
    rw [Real.mul_rpow (Real.rpow_nonneg (hla₁ n).le _) (hFnn _), ← Real.rpow_mul (hla₁ n).le, div_mul_cancel₀ _ hp1_pos.ne', Real.rpow_ofNat]
  have hgn_p2_eq : ∀ p, gn p ^ p₂ = la₂ n ^ 5 * G (T2 p) ^ p₂ := fun p => by
    dsimp only [gn, α₂]
    rw [Real.mul_rpow (Real.rpow_nonneg (hla₂ n).le _) (hGnn _), ← Real.rpow_mul (hla₂ n).le, div_mul_cancel₀ _ hp2_pos.ne', Real.rpow_ofNat]
  have hfn_p1_res := integral_spacetime_rescale (fun q => F q ^ p₁) hFp_m (fun q => Real.rpow_nonneg (hFnn q) p₁) hFp_int (hla₁ n) (t₀ n) (τ₁ n) (x₁ n)
  have hgn_p2_res := integral_spacetime_rescale (fun q => G q ^ p₂) hGp_m (fun q => Real.rpow_nonneg (hGnn q) p₂) hGp_int (hla₂ n) (t₀ n) (τ₂ n) (x₂ n)
  have hfn_p1_int : Integrable (fun p => fn p ^ p₁) μST := hfn_p1_res.1.congr (of_forall fun p => (hfn_p1_eq p).symm)
  have hgn_p2_int : Integrable (fun p => gn p ^ p₂) μST := hgn_p2_res.1.congr (of_forall fun p => (hgn_p2_eq p).symm)
  have hfn_p1_le : ∫ p, fn p ^ p₁ ∂μST ≤ M₁ := by
    have heq : ∫ p, fn p ^ p₁ ∂μST = ∫ q, F q ^ p₁ ∂μST := by
      simp_rw [hfn_p1_eq]; exact hfn_p1_res.2
    rw [heq]; exact hFp_val
  have hgn_p2_le : ∫ p, gn p ^ p₂ ∂μST ≤ M₂ := by
    have heq : ∫ p, gn p ^ p₂ ∂μST = ∫ q, G q ^ p₂ ∂μST := by
      simp_rw [hgn_p2_eq]; exact hgn_p2_res.2
    rw [heq]; exact hGp_val
  have hprod_int : Integrable (fun p => fn p * gn p) μST := by
    refine ((hfn_p1_int.const_mul (1 / p₁)).add (hgn_p2_int.const_mul (1 / p₂))).mono'
      (((continuous_const.mul (hFc.comp hT1_c)).mul (continuous_const.mul (hGc.comp hT2_c))).aestronglyMeasurable)
      (of_forall fun p => by
        rw [Real.norm_of_nonneg (mul_nonneg (hfn_nn p) (hgn_nn p))]
        have hy := Real.young_inequality_of_nonneg (hfn_nn p) (hgn_nn p) hpq
        simp only [Pi.add_apply]
        linarith only [hy, show fn p ^ p₁ / p₁ = 1 / p₁ * fn p ^ p₁ by ring,
          show gn p ^ p₂ / p₂ = 1 / p₂ * gn p ^ p₂ by ring])
  let S1 : Set (ℝ × R3) := T1 ⁻¹' KR
  let S2 : Set (ℝ × R3) := T2 ⁻¹' KR
  have hS1_m : MeasurableSet S1 := hKR_m.preimage hT1_c.measurable
  have hS2_m : MeasurableSet S2 := hKR_m.preimage hT2_c.measurable
  have hfn_out : ∫ p, S1ᶜ.indicator (fun p => fn p ^ p₁) p ∂μST < δ1 := by
    have hpt : (fun p => S1ᶜ.indicator (fun p => fn p ^ p₁) p) =
        fun p => la₁ n ^ 5 * KRᶜ.indicator (fun q => F q ^ p₁) (T1 p) := by
      ext p; by_cases hp : p ∈ S1ᶜ
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (show T1 p ∈ KRᶜ from hp), hfn_p1_eq p]
      · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (show T1 p ∉ KRᶜ from hp), mul_zero]
    rw [hpt]
    have hr := integral_spacetime_rescale (KRᶜ.indicator fun q => F q ^ p₁) (hFp_m.indicator hKR_m.compl)
      (fun q => Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (hFnn _) p₁) q)
      (hFp_int.indicator hKR_m.compl) (hla₁ n) (t₀ n) (τ₁ n) (x₁ n)
    rw [hr.2, integral_indicator hKR_m.compl]; exact hR1_t
  have hgn_out : ∫ p, S2ᶜ.indicator (fun p => gn p ^ p₂) p ∂μST < δ2 := by
    have hpt : (fun p => S2ᶜ.indicator (fun p => gn p ^ p₂) p) =
        fun p => la₂ n ^ 5 * KRᶜ.indicator (fun q => G q ^ p₂) (T2 p) := by
      ext p; by_cases hp : p ∈ S2ᶜ
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (show T2 p ∈ KRᶜ from hp), hgn_p2_eq p]
      · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (show T2 p ∉ KRᶜ from hp), mul_zero]
    rw [hpt]
    have hr := integral_spacetime_rescale (KRᶜ.indicator fun q => G q ^ p₂) (hGp_m.indicator hKR_m.compl)
      (fun q => Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (hGnn _) p₂) q)
      (hGp_int.indicator hKR_m.compl) (hla₂ n) (t₀ n) (τ₂ n) (x₂ n)
    rw [hr.2, integral_indicator hKR_m.compl]; exact hR2_t
  have hsplit : ∫ p, fn p * gn p ∂μST ≤
      (∫ p, (S1 ∩ S2).indicator (fun p => fn p * gn p) p ∂μST) +
      (∫ p, S1ᶜ.indicator (fun p => fn p * gn p) p ∂μST) +
      (∫ p, S2ᶜ.indicator (fun p => fn p * gn p) p ∂μST) := by
    have h1 := hprod_int.indicator (hS1_m.inter hS2_m)
    have h2 := hprod_int.indicator hS1_m.compl
    have h3 := hprod_int.indicator hS2_m.compl
    have hm := integral_mono hprod_int ((h1.add h2).add h3) fun p => by
      simp only [Pi.add_apply]
      by_cases hp1 : p ∈ S1
      · by_cases hp2 : p ∈ S2
        · rw [Set.indicator_of_mem (show p ∈ S1 ∩ S2 from ⟨hp1, hp2⟩), Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hp1),
            Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hp2), add_zero, add_zero]
        · rw [Set.indicator_of_notMem (fun h => hp2 h.2), Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hp1),
            Set.indicator_of_mem (Set.mem_compl hp2), zero_add, zero_add]
      · rw [Set.indicator_of_notMem (fun h => hp1 h.1), Set.indicator_of_mem (Set.mem_compl hp1), zero_add]
        linarith [Set.indicator_nonneg (s := S2ᶜ) (f := fun p => fn p * gn p) (fun _ _ => mul_nonneg (hfn_nn _) (hgn_nn _)) p]
    have h12 : Integrable (fun p => (S1 ∩ S2).indicator (fun p => fn p * gn p) p + S1ᶜ.indicator (fun p => fn p * gn p) p) μST := h1.add h2
    simp only [Pi.add_apply] at hm
    rwa [integral_add h12 h3, integral_add h1 h2] at hm
  -- Tail 1
  have ht1_lt : ∫ p, S1ᶜ.indicator (fun p => fn p * gn p) p ∂μST < ε / 3 := by
    have hcoef1 : 0 < c1⁻¹ ^ p₁ / p₁ := by positivity
    have hmono := integral_mono (hprod_int.indicator hS1_m.compl)
      (((hfn_p1_int.indicator hS1_m.compl).const_mul (c1⁻¹ ^ p₁ / p₁)).add (hgn_p2_int.const_mul (c1 ^ p₂ / p₂))) fun p => by
      simp only [Pi.add_apply]
      by_cases hp : p ∈ S1ᶜ
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
        have hy := young_weighted (hfn_nn p) (hgn_nn p) (inv_pos.mpr hc1_pos) hpq
        rwa [inv_inv] at hy
      · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, mul_zero, zero_add]
        exact mul_nonneg (by positivity) (Real.rpow_nonneg (hgn_nn p) p₂)
    simp only [Pi.add_apply] at hmono
    rw [integral_add ((hfn_p1_int.indicator hS1_m.compl).const_mul _) (hgn_p2_int.const_mul _),
      integral_const_mul, integral_const_mul] at hmono
    have hA : c1⁻¹ ^ p₁ / p₁ * (∫ p, S1ᶜ.indicator (fun p => fn p ^ p₁) p ∂μST) < ε / 6 := by
      have h1 := mul_lt_mul_of_pos_left hfn_out hcoef1
      have h2 : c1⁻¹ ^ p₁ / p₁ * δ1 ≤ ε / 6 := by
        dsimp only [δ1]
        have hpos : 0 < c1⁻¹ ^ p₁ / p₁ + 1 := by positivity
        have hm := mul_le_mul_of_nonneg_right (show c1⁻¹ ^ p₁ / p₁ ≤ c1⁻¹ ^ p₁ / p₁ + 1 by linarith)
          (by positivity : 0 ≤ ε / (6 * (c1⁻¹ ^ p₁ / p₁ + 1)))
        have heq : (c1⁻¹ ^ p₁ / p₁ + 1) * (ε / (6 * (c1⁻¹ ^ p₁ / p₁ + 1))) = ε / 6 := by field_simp [hpos.ne']
        linarith only [hm, heq]
      linarith only [h1, h2]
    have hB : c1 ^ p₂ / p₂ * (∫ p, gn p ^ p₂ ∂μST) ≤ ε / 10 := by
      have hm := mul_le_mul_of_nonneg_left (hgn_p2_le.trans (by linarith : M₂ ≤ M₂ + 1)) (by positivity : 0 ≤ c1 ^ p₂ / p₂)
      linarith only [hm, hc1_p2]
    linarith only [hmono, hA, hB, hε]
  -- Tail 2
  have ht2_lt : ∫ p, S2ᶜ.indicator (fun p => fn p * gn p) p ∂μST < ε / 3 := by
    have hcoef2 : 0 < c2⁻¹ ^ p₂ / p₂ := by positivity
    have hmono := integral_mono (hprod_int.indicator hS2_m.compl)
      ((hfn_p1_int.const_mul (c2 ^ p₁ / p₁)).add ((hgn_p2_int.indicator hS2_m.compl).const_mul (c2⁻¹ ^ p₂ / p₂))) fun p => by
      simp only [Pi.add_apply]
      by_cases hp : p ∈ S2ᶜ
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
        exact young_weighted (hfn_nn p) (hgn_nn p) hc2_pos hpq
      · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, mul_zero, add_zero]
        exact mul_nonneg (by positivity) (Real.rpow_nonneg (hfn_nn p) p₁)
    simp only [Pi.add_apply] at hmono
    rw [integral_add (hfn_p1_int.const_mul _) ((hgn_p2_int.indicator hS2_m.compl).const_mul _),
      integral_const_mul, integral_const_mul] at hmono
    have hA : c2 ^ p₁ / p₁ * (∫ p, fn p ^ p₁ ∂μST) ≤ ε / 10 := by
      have hm := mul_le_mul_of_nonneg_left (hfn_p1_le.trans (by linarith : M₁ ≤ M₁ + 1)) (by positivity : 0 ≤ c2 ^ p₁ / p₁)
      linarith only [hm, hc2_p1]
    have hB : c2⁻¹ ^ p₂ / p₂ * (∫ p, S2ᶜ.indicator (fun p => gn p ^ p₂) p ∂μST) < ε / 6 := by
      have h1 := mul_lt_mul_of_pos_left hgn_out hcoef2
      have h2 : c2⁻¹ ^ p₂ / p₂ * δ2 ≤ ε / 6 := by
        dsimp only [δ2]
        have hpos : 0 < c2⁻¹ ^ p₂ / p₂ + 1 := by positivity
        have hm := mul_le_mul_of_nonneg_right (show c2⁻¹ ^ p₂ / p₂ ≤ c2⁻¹ ^ p₂ / p₂ + 1 by linarith)
          (by positivity : 0 ≤ ε / (6 * (c2⁻¹ ^ p₂ / p₂ + 1)))
        have heq : (c2⁻¹ ^ p₂ / p₂ + 1) * (ε / (6 * (c2⁻¹ ^ p₂ / p₂ + 1))) = ε / 6 := by field_simp [hpos.ne']
        linarith only [hm, heq]
      linarith only [h1, h2]
    linarith only [hmono, hA, hB, hε]
  -- Core on S1 ∩ S2: 3-case orthogonality
  have hcore_lt : ∫ p, (S1 ∩ S2).indicator (fun p => fn p * gn p) p ∂μST < ε / 3 := by
    have hKR_one_int : Integrable (KR.indicator (fun _ : ℝ × R3 => (1 : ℝ))) μST :=
      (integrable_indicator_iff hKR_m).mpr (integrableOn_const (C := (1 : ℝ)) (hs := hKR_lt.ne))
    have hB_pow : ∀ {r α : ℝ}, 0 < r → r < B⁻¹ → α_min ≤ α → r ^ α * (MF * MG * VR) < ε / 4 := by
      intro r α hr hrB hα
      have hr1 : r ≤ 1 := hrB.le.trans (inv_le_one_of_one_le₀ hB_ge1)
      have hr_le : r ^ α ≤ r ^ α_min := Real.rpow_le_rpow_of_exponent_ge hr hr1 hα
      have hr_lt : r ^ α_min < (B⁻¹) ^ α_min := Real.rpow_lt_rpow hr.le hrB hαm_pos
      have hB_big : (4 * P_bd / ε) ^ (1 / α_min) < B := by
        linarith [le_max_right (1 : ℝ) ((4 * P_bd / ε) ^ (1 / α_min) + 1)]
      have hBp : 4 * P_bd / ε < B ^ α_min := by
        have h := Real.rpow_lt_rpow (by positivity) hB_big hαm_pos
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hαm_pos.ne', Real.rpow_one] at h
      have hinv : (B⁻¹) ^ α_min < ε / (4 * P_bd) := by
        rw [Real.inv_rpow hB_pos.le]
        have h := inv_strictAnti₀ (by positivity : 0 < 4 * P_bd / ε) hBp
        rwa [inv_div] at h
      have hlt' : r ^ α < ε / (4 * P_bd) := (hr_le.trans_lt hr_lt).trans hinv
      have h1 : r ^ α * (MF * MG * VR) ≤ r ^ α * P_bd := by
        dsimp only [P_bd]; nlinarith [show 0 ≤ r ^ α * (MF * MG) by positivity]
      have h2 : r ^ α * P_bd < ε / 4 := by
        have h := mul_lt_mul_of_pos_right hlt' hP_pos
        have heq : ε / (4 * P_bd) * P_bd = ε / 4 := by field_simp [hP_pos.ne']
        linarith only [h, heq]
      linarith only [h1, h2]
    have horth_n := hN₀ n hn
    by_cases h1 : B < la₁ n / la₂ n
    · -- Frame 1: factor (la₂ / la₁)^α₂
      have hres := integral_spacetime_rescale (KR.indicator fun _ => (1 : ℝ)) (measurable_const.indicator hKR_m)
        (fun _ => Set.indicator_nonneg (fun _ _ => by norm_num) _) hKR_one_int (hla₁ n) (t₀ n) (τ₁ n) (x₁ n)
      have hpt : ∀ p : ℝ × R3, (S1 ∩ S2).indicator (fun p => fn p * gn p) p ≤
          ((la₂ n / la₁ n) ^ α₂ * (MF * MG)) * (la₁ n ^ 5 * KR.indicator (fun _ => (1 : ℝ)) (T1 p)) := fun p => by
        by_cases hp : p ∈ S1 ∩ S2
        · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (show T1 p ∈ KR from hp.1), mul_one]
          have hcoef : la₁ n ^ α₁ * la₂ n ^ α₂ = (la₂ n / la₁ n) ^ α₂ * la₁ n ^ 5 := by
            rw [Real.div_rpow (hla₂ n).le (hla₁ n).le, div_eq_mul_inv, mul_assoc,
              ← Real.rpow_ofNat (la₁ n) 5, ← hα_sum, Real.rpow_add (hla₁ n),
              mul_comm (la₁ n ^ α₁) (la₁ n ^ α₂), ← mul_assoc (la₁ n ^ α₂)⁻¹,
              inv_mul_cancel₀ (Real.rpow_pos_of_pos (hla₁ n) α₂).ne', one_mul, mul_comm]
          have hFG : F (T1 p) * G (T2 p) ≤ MF * MG :=
            mul_le_mul (hMF_bd _ hp.1) (hMG_bd _ hp.2) (hGnn _) (by positivity)
          have hm := mul_le_mul_of_nonneg_left hFG (by positivity : 0 ≤ la₁ n ^ α₁ * la₂ n ^ α₂)
          dsimp only [fn, gn]
          calc la₁ n ^ α₁ * F (T1 p) * (la₂ n ^ α₂ * G (T2 p))
              = (la₁ n ^ α₁ * la₂ n ^ α₂) * (F (T1 p) * G (T2 p)) := by ring
            _ ≤ (la₁ n ^ α₁ * la₂ n ^ α₂) * (MF * MG) := hm
            _ = (la₂ n / la₁ n) ^ α₂ * (MF * MG) * la₁ n ^ 5 := by rw [hcoef]; ring
        · rw [Set.indicator_of_notMem hp]; exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
            (Set.indicator_nonneg (fun _ _ => by norm_num) _))
      have hmono := integral_mono (hprod_int.indicator (hS1_m.inter hS2_m))
        (hres.1.const_mul ((la₂ n / la₁ n) ^ α₂ * (MF * MG))) hpt
      rw [integral_const_mul, hres.2, integral_indicator hKR_m, setIntegral_const, Measure.real_def, smul_eq_mul, mul_one] at hmono
      have hinv : la₂ n / la₁ n < B⁻¹ := by have h := inv_strictAnti₀ hB_pos h1; rwa [inv_div] at h
      have hlt := hB_pow (div_pos (hla₂ n) (hla₁ n)) hinv (min_le_right α₁ α₂)
      have hrw : (la₂ n / la₁ n) ^ α₂ * (MF * MG) * VR = (la₂ n / la₁ n) ^ α₂ * (MF * MG * VR) := by ring
      linarith only [hmono, hlt, hrw, hε]
    · by_cases h2 : B < la₂ n / la₁ n
      · -- Frame 2: factor (la₁ / la₂)^α₁
        have hres := integral_spacetime_rescale (KR.indicator fun _ => (1 : ℝ)) (measurable_const.indicator hKR_m)
          (fun _ => Set.indicator_nonneg (fun _ _ => by norm_num) _) hKR_one_int (hla₂ n) (t₀ n) (τ₂ n) (x₂ n)
        have hpt : ∀ p : ℝ × R3, (S1 ∩ S2).indicator (fun p => fn p * gn p) p ≤
            ((la₁ n / la₂ n) ^ α₁ * (MF * MG)) * (la₂ n ^ 5 * KR.indicator (fun _ => (1 : ℝ)) (T2 p)) := fun p => by
          by_cases hp : p ∈ S1 ∩ S2
          · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (show T2 p ∈ KR from hp.2), mul_one]
            have hcoef : la₁ n ^ α₁ * la₂ n ^ α₂ = (la₁ n / la₂ n) ^ α₁ * la₂ n ^ 5 := by
              rw [Real.div_rpow (hla₁ n).le (hla₂ n).le, div_eq_mul_inv, mul_assoc,
                ← Real.rpow_ofNat (la₂ n) 5, ← hα_sum, Real.rpow_add (hla₂ n),
                ← mul_assoc (la₂ n ^ α₁)⁻¹, inv_mul_cancel₀ (Real.rpow_pos_of_pos (hla₂ n) α₁).ne', one_mul]
            have hFG : F (T1 p) * G (T2 p) ≤ MF * MG :=
              mul_le_mul (hMF_bd _ hp.1) (hMG_bd _ hp.2) (hGnn _) (by positivity)
            have hm := mul_le_mul_of_nonneg_left hFG (by positivity : 0 ≤ la₁ n ^ α₁ * la₂ n ^ α₂)
            dsimp only [fn, gn]
            calc la₁ n ^ α₁ * F (T1 p) * (la₂ n ^ α₂ * G (T2 p))
                = (la₁ n ^ α₁ * la₂ n ^ α₂) * (F (T1 p) * G (T2 p)) := by ring
              _ ≤ (la₁ n ^ α₁ * la₂ n ^ α₂) * (MF * MG) := hm
              _ = (la₁ n / la₂ n) ^ α₁ * (MF * MG) * la₂ n ^ 5 := by rw [hcoef]; ring
          · rw [Set.indicator_of_notMem hp]; exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
              (Set.indicator_nonneg (fun _ _ => by norm_num) _))
        have hmono := integral_mono (hprod_int.indicator (hS1_m.inter hS2_m))
          (hres.1.const_mul ((la₁ n / la₂ n) ^ α₁ * (MF * MG))) hpt
        rw [integral_const_mul, hres.2, integral_indicator hKR_m, setIntegral_const, Measure.real_def, smul_eq_mul, mul_one] at hmono
        have hinv : la₁ n / la₂ n < B⁻¹ := by have h := inv_strictAnti₀ hB_pos h2; rwa [inv_div] at h
        have hlt := hB_pow (div_pos (hla₁ n) (hla₂ n)) hinv (min_le_left α₁ α₂)
        have hrw : (la₁ n / la₂ n) ^ α₁ * (MF * MG) * VR = (la₁ n / la₂ n) ^ α₁ * (MF * MG * VR) := by ring
        linarith only [hmono, hlt, hrw, hε]
      · -- Both ratios ≤ B: S1 ∩ S2 = ∅!
        push Not at h1 h2
        have hsum_big : 2 * B * (R + 1) + 2 * Real.sqrt B * (R + 1) <
            la₁ n * la₂ n * |τ₁ n - τ₂ n| + Real.sqrt (la₁ n * la₂ n) * ‖x₁ n - x₂ n‖ := by
          dsimp only [M_orth] at horth_n; linarith only [horth_n, h1, h2]
        have hempty : S1 ∩ S2 = ∅ := by
          ext p; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
          intro hp1 hp2
          have ht_bd : la₁ n * la₂ n * |τ₁ n - τ₂ n| ≤ 2 * B * R := by
            have h1t : |p.1 - t₀ n - τ₁ n| ≤ R / la₁ n ^ 2 := by
              have h := abs_le.mpr hp1.1
              rw [abs_mul, abs_of_pos (sq_pos_of_pos (hla₁ n))] at h
              exact (le_div_iff₀ (sq_pos_of_pos (hla₁ n))).mpr (by linarith)
            have h2t : |p.1 - t₀ n - τ₂ n| ≤ R / la₂ n ^ 2 := by
              have h := abs_le.mpr hp2.1
              rw [abs_mul, abs_of_pos (sq_pos_of_pos (hla₂ n))] at h
              exact (le_div_iff₀ (sq_pos_of_pos (hla₂ n))).mpr (by linarith)
            have htri : |τ₁ n - τ₂ n| ≤ |p.1 - t₀ n - τ₁ n| + |p.1 - t₀ n - τ₂ n| := by
              have heq : τ₁ n - τ₂ n = -(p.1 - t₀ n - τ₁ n) + (p.1 - t₀ n - τ₂ n) := by ring
              rw [heq]; exact (abs_add_le _ _).trans (by rw [abs_neg])
            have hm := mul_le_mul_of_nonneg_left (htri.trans (add_le_add h1t h2t)) (by positivity : 0 ≤ la₁ n * la₂ n)
            have heq : la₁ n * la₂ n * (R / la₁ n ^ 2 + R / la₂ n ^ 2) = (la₂ n / la₁ n + la₁ n / la₂ n) * R := by
              field_simp [(hla₁ n).ne', (hla₂ n).ne']
            rw [heq] at hm
            nlinarith [h1, h2, hR_pos]
          have hx_bd : Real.sqrt (la₁ n * la₂ n) * ‖x₁ n - x₂ n‖ ≤ 2 * Real.sqrt B * R := by
            have hd1 : ‖p.2 - x₁ n‖ ≤ R / la₁ n := by
              have h := hp1.2; rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (hla₁ n)] at h
              exact (le_div_iff₀ (hla₁ n)).mpr (by linarith)
            have hd2 : ‖p.2 - x₂ n‖ ≤ R / la₂ n := by
              have h := hp2.2; rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (hla₂ n)] at h
              exact (le_div_iff₀ (hla₂ n)).mpr (by linarith)
            have htri : ‖x₁ n - x₂ n‖ ≤ ‖p.2 - x₁ n‖ + ‖p.2 - x₂ n‖ := by
              have heq : x₁ n - x₂ n = -(p.2 - x₁ n) + (p.2 - x₂ n) := by abel
              rw [heq]; exact (norm_add_le _ _).trans (by rw [norm_neg])
            have hm := mul_le_mul_of_nonneg_left (htri.trans (add_le_add hd1 hd2)) (Real.sqrt_nonneg (la₁ n * la₂ n))
            have hsr_mul : Real.sqrt (la₁ n * la₂ n) = Real.sqrt (la₁ n) * Real.sqrt (la₂ n) := Real.sqrt_mul (hla₁ n).le _
            have h1' : Real.sqrt (la₁ n * la₂ n) * (R / la₁ n) = Real.sqrt (la₂ n / la₁ n) * R := by
              have hsr1 : Real.sqrt (la₁ n) ≠ 0 := (Real.sqrt_pos.mpr (hla₁ n)).ne'
              have hsq1 : Real.sqrt (la₁ n) ^ 2 = la₁ n := Real.sq_sqrt (hla₁ n).le
              calc Real.sqrt (la₁ n * la₂ n) * (R / la₁ n)
                  = Real.sqrt (la₁ n) * Real.sqrt (la₂ n) * (R / (Real.sqrt (la₁ n) ^ 2)) := by rw [hsr_mul, hsq1]
                _ = Real.sqrt (la₂ n) / Real.sqrt (la₁ n) * R := by field_simp [hsr1]
                _ = Real.sqrt (la₂ n / la₁ n) * R := by rw [Real.sqrt_div (hla₂ n).le]
            have h2' : Real.sqrt (la₁ n * la₂ n) * (R / la₂ n) = Real.sqrt (la₁ n / la₂ n) * R := by
              have hsr2 : Real.sqrt (la₂ n) ≠ 0 := (Real.sqrt_pos.mpr (hla₂ n)).ne'
              have hsq2 : Real.sqrt (la₂ n) ^ 2 = la₂ n := Real.sq_sqrt (hla₂ n).le
              calc Real.sqrt (la₁ n * la₂ n) * (R / la₂ n)
                  = Real.sqrt (la₁ n) * Real.sqrt (la₂ n) * (R / (Real.sqrt (la₂ n) ^ 2)) := by rw [hsr_mul, hsq2]
                _ = Real.sqrt (la₁ n) / Real.sqrt (la₂ n) * R := by field_simp [hsr2]
                _ = Real.sqrt (la₁ n / la₂ n) * R := by rw [Real.sqrt_div (hla₁ n).le]
            have heq : Real.sqrt (la₁ n * la₂ n) * (R / la₁ n + R / la₂ n) =
                Real.sqrt (la₂ n / la₁ n) * R + Real.sqrt (la₁ n / la₂ n) * R := by rw [mul_add, h1', h2']
            rw [heq] at hm
            have hs1 : Real.sqrt (la₂ n / la₁ n) ≤ Real.sqrt B := Real.sqrt_le_sqrt h2
            have hs2 : Real.sqrt (la₁ n / la₂ n) ≤ Real.sqrt B := Real.sqrt_le_sqrt h1
            nlinarith [hs1, hs2, hR_pos]
          have hBsr : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
          nlinarith only [hsum_big, ht_bd, hx_bd, hB_pos, hBsr]
        rw [hempty]; simp only [Set.indicator_empty, integral_zero]; linarith
  linarith only [hsplit, ht1_lt, ht2_lt, hcore_lt, hε]

-- ============================================================================

-- Section: Quintic Residual Derivative Bound & Main Assembly Theorem
-- ============================================================================

lemma sum_quintic_fderiv_bound {J : ℕ} (v : Fin J → R3 → ℂ) (hv : ∀ j, Differentiable ℝ (v j))
    (y : R3) (k : Fin 3) :
    ‖fderiv ℝ (fun z : R3 => (∑ j : Fin J, ((‖v j z‖ ^ 4 : ℝ) : ℂ) * v j z) -
        ((‖∑ j : Fin J, v j z‖ ^ 4 : ℝ) : ℂ) * (∑ j : Fin J, v j z)) y (single k 1)‖ ≤
      160 * ((J : ℝ) ^ 3 + 1) * ∑ j : Fin J, ∑ i ∈ Finset.univ.erase j,
        (‖fderiv ℝ (v j) y (single k 1)‖ * ‖v j y‖ ^ 3 * ‖v i y‖ +
         ‖fderiv ℝ (v j) y (single k 1)‖ * ‖v i y‖ ^ 4) := by
  classical
  have hdiff_q : ∀ (f : R3 → ℂ), Differentiable ℝ f → Differentiable ℝ (fun z => ((‖f z‖ ^ 4 : ℝ) : ℂ) * f z) := fun f hf => by
    have heq : (fun z => ((‖f z‖ ^ 4 : ℝ) : ℂ) * f z) = fun z => (f z) ^ 3 * (star (f z)) ^ 2 :=
      funext fun z => complex_quintic_eq (f z)
    rw [heq]
    exact (hf.pow 3).mul ((Complex.conjCLE.differentiable.comp hf).pow 2)
  have hdiff_sum : Differentiable ℝ (fun z : R3 => ∑ j : Fin J, v j z) :=
    Differentiable.fun_sum fun j _ => hv j
  have hdiff_lhs : Differentiable ℝ (fun z : R3 => ∑ j : Fin J, ((‖v j z‖ ^ 4 : ℝ) : ℂ) * v j z) :=
    Differentiable.fun_sum fun j _ => hdiff_q (v j) (hv j)
  have hfd_sub : fderiv ℝ (fun z : R3 => (∑ j : Fin J, ((‖v j z‖ ^ 4 : ℝ) : ℂ) * v j z) -
        ((‖∑ j : Fin J, v j z‖ ^ 4 : ℝ) : ℂ) * (∑ j : Fin J, v j z)) y (single k 1) =
      (∑ j : Fin J, fderiv ℝ (fun z => ((‖v j z‖ ^ 4 : ℝ) : ℂ) * v j z) y (single k 1)) -
        fderiv ℝ (fun z => ((‖∑ j : Fin J, v j z‖ ^ 4 : ℝ) : ℂ) * (∑ j : Fin J, v j z)) y (single k 1) := by
    have h1 := (hdiff_lhs y).hasFDerivAt.sub ((hdiff_q _ hdiff_sum) y).hasFDerivAt
    change fderiv ℝ ((fun z : R3 => ∑ j : Fin J, ((‖v j z‖ ^ 4 : ℝ) : ℂ) * v j z) - (fun z : R3 => ((‖∑ j : Fin J, v j z‖ ^ 4 : ℝ) : ℂ) * (∑ j : Fin J, v j z))) y (single k 1) = _
    rw [h1.fderiv, ContinuousLinearMap.sub_apply]
    congr 1
    have h2 : HasFDerivAt (fun z : R3 => ∑ j : Fin J, ((‖v j z‖ ^ 4 : ℝ) : ℂ) * v j z)
        (∑ j : Fin J, fderiv ℝ (fun z => ((‖v j z‖ ^ 4 : ℝ) : ℂ) * v j z) y) y :=
      HasFDerivAt.fun_sum fun j _ => ((hdiff_q (v j) (hv j)) y).hasFDerivAt
    rw [h2.fderiv, ContinuousLinearMap.coe_sum', Finset.sum_apply]
  have hfd_u : fderiv ℝ (fun z : R3 => ∑ j : Fin J, v j z) y (single k 1) =
      ∑ j : Fin J, fderiv ℝ (v j) y (single k 1) := by
    have h2 : HasFDerivAt (fun z : R3 => ∑ j : Fin J, v j z) (∑ j : Fin J, fderiv ℝ (v j) y) y :=
      HasFDerivAt.fun_sum fun j _ => (hv j y).hasFDerivAt
    rw [h2.fderiv, ContinuousLinearMap.coe_sum', Finset.sum_apply]
  set u : ℂ := ∑ j : Fin J, v j y
  have hrew : fderiv ℝ (fun z : R3 => (∑ j : Fin J, ((‖v j z‖ ^ 4 : ℝ) : ℂ) * v j z) -
        ((‖∑ j : Fin J, v j z‖ ^ 4 : ℝ) : ℂ) * (∑ j : Fin J, v j z)) y (single k 1) =
      ∑ j : Fin J,
        (3 * ((v j y) ^ 2 * (star (v j y)) ^ 2 - u ^ 2 * (star u) ^ 2) * fderiv ℝ (v j) y (single k 1) +
         2 * ((v j y) ^ 3 * star (v j y) - u ^ 3 * star u) * star (fderiv ℝ (v j) y (single k 1))) := by
    rw [hfd_sub, fderiv_quintic_eq hdiff_sum y (single k 1), hfd_u]
    simp_rw [fderiv_quintic_eq (hv _) y (single k 1)]
    have hsub_gen : ∀ c₁ c₂ : ℂ, c₁ * (∑ j : Fin J, fderiv ℝ (v j) y (single k 1)) +
        c₂ * star (∑ j : Fin J, fderiv ℝ (v j) y (single k 1)) =
        ∑ j : Fin J, (c₁ * fderiv ℝ (v j) y (single k 1) + c₂ * star (fderiv ℝ (v j) y (single k 1))) := fun c₁ c₂ => by
      rw [star_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    change (∑ j : Fin J, (3 * (v j y) ^ 2 * (star (v j y)) ^ 2 * fderiv ℝ (v j) y (single k 1) + 2 * (v j y) ^ 3 * star (v j y) * star (fderiv ℝ (v j) y (single k 1)))) - (3 * u ^ 2 * (star u) ^ 2 * (∑ j : Fin J, fderiv ℝ (v j) y (single k 1)) + 2 * u ^ 3 * star u * star (∑ j : Fin J, fderiv ℝ (v j) y (single k 1))) = _
    rw [hsub_gen (3 * u ^ 2 * (star u) ^ 2) (2 * u ^ 3 * star u), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hrew]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  set A : ℂ := v j y
  set B : ℂ := ∑ i ∈ Finset.univ.erase j, v i y
  have hu_eq : u = A + B := by
    dsimp only [u, A, B]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hq := complex_quartic_diff_bound A B
  have h1 : ‖A ^ 2 * (star A) ^ 2 - u ^ 2 * (star u) ^ 2‖ ≤ 32 * (‖A‖ ^ 3 * ‖B‖ + ‖B‖ ^ 4) := by
    rw [hu_eq, ← neg_sub, norm_neg]; exact hq.1
  have h2 : ‖A ^ 3 * star A - u ^ 3 * star u‖ ≤ 32 * (‖A‖ ^ 3 * ‖B‖ + ‖B‖ ^ 4) := by
    rw [hu_eq, ← neg_sub, norm_neg]; exact hq.2
  have htri := norm_add_le
    (3 * (A ^ 2 * (star A) ^ 2 - u ^ 2 * (star u) ^ 2) * fderiv ℝ (v j) y (single k 1))
    (2 * (A ^ 3 * star A - u ^ 3 * star u) * star (fderiv ℝ (v j) y (single k 1)))
  simp only [norm_mul, Complex.norm_ofNat, norm_star] at htri
  have hB1 : ‖B‖ ≤ ∑ i ∈ Finset.univ.erase j, ‖v i y‖ := norm_sum_le _ _
  have hB4 : ‖B‖ ^ 4 ≤ (J : ℝ) ^ 3 * ∑ i ∈ Finset.univ.erase j, ‖v i y‖ ^ 4 := by
    have ha := pow_le_pow_left₀ (norm_nonneg _) hB1 4
    have hb := finset_sum_pow_le (Finset.univ.erase j) (f := fun i => ‖v i y‖) (fun _ _ => norm_nonneg _) (m := 4) (by norm_num)
    have hcard : ((Finset.univ.erase j).card : ℝ) ≤ (J : ℝ) := by
      have : (Finset.univ.erase j).card ≤ (Finset.univ : Finset (Fin J)).card := Finset.card_le_card (Finset.erase_subset _ _)
      simpa using (Nat.cast_le (α := ℝ)).mpr this
    have hc3 : ((Finset.univ.erase j).card : ℝ) ^ 3 ≤ (J : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 3
    exact ha.trans (hb.trans (mul_le_mul_of_nonneg_right hc3 (Finset.sum_nonneg fun _ _ => by positivity)))
  have hAB : ‖A‖ ^ 3 * ‖B‖ + ‖B‖ ^ 4 ≤ ((J : ℝ) ^ 3 + 1) * ∑ i ∈ Finset.univ.erase j, (‖A‖ ^ 3 * ‖v i y‖ + ‖v i y‖ ^ 4) := by
    rw [Finset.sum_add_distrib]
    have hm1 : ‖A‖ ^ 3 * ‖B‖ ≤ ∑ i ∈ Finset.univ.erase j, ‖A‖ ^ 3 * ‖v i y‖ := by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hB1 (by positivity)
    have hs1 : 0 ≤ ∑ i ∈ Finset.univ.erase j, ‖A‖ ^ 3 * ‖v i y‖ := Finset.sum_nonneg fun _ _ => by positivity
    have hs2 : 0 ≤ ∑ i ∈ Finset.univ.erase j, ‖v i y‖ ^ 4 := Finset.sum_nonneg fun _ _ => by positivity
    nlinarith [hm1, hB4, hs1, hs2, show (0 : ℝ) ≤ (J : ℝ) ^ 3 by positivity]
  have hdb_nn : 0 ≤ ‖fderiv ℝ (v j) y (single k 1)‖ := norm_nonneg _
  have hm_all : 3 * ‖A ^ 2 * (star A) ^ 2 - u ^ 2 * (star u) ^ 2‖ * ‖fderiv ℝ (v j) y (single k 1)‖ +
      2 * ‖A ^ 3 * star A - u ^ 3 * star u‖ * ‖fderiv ℝ (v j) y (single k 1)‖ ≤
      160 * ((J : ℝ) ^ 3 + 1) * ∑ i ∈ Finset.univ.erase j,
        (‖fderiv ℝ (v j) y (single k 1)‖ * ‖A‖ ^ 3 * ‖v i y‖ + ‖fderiv ℝ (v j) y (single k 1)‖ * ‖v i y‖ ^ 4) := by
    have h5 : 3 * ‖A ^ 2 * (star A) ^ 2 - u ^ 2 * (star u) ^ 2‖ + 2 * ‖A ^ 3 * star A - u ^ 3 * star u‖ ≤
        160 * (‖A‖ ^ 3 * ‖B‖ + ‖B‖ ^ 4) := by linarith only [h1, h2]
    have h6 := mul_le_mul_of_nonneg_right (h5.trans (mul_le_mul_of_nonneg_left hAB (by norm_num))) hdb_nn
    have heq : 160 * (((J : ℝ) ^ 3 + 1) * ∑ i ∈ Finset.univ.erase j, (‖A‖ ^ 3 * ‖v i y‖ + ‖v i y‖ ^ 4)) *
        ‖fderiv ℝ (v j) y (single k 1)‖ =
        160 * ((J : ℝ) ^ 3 + 1) * ∑ i ∈ Finset.univ.erase j,
          (‖fderiv ℝ (v j) y (single k 1)‖ * ‖A‖ ^ 3 * ‖v i y‖ + ‖fderiv ℝ (v j) y (single k 1)‖ * ‖v i y‖ ^ 4) := by
      have hstep : 160 * (((J : ℝ) ^ 3 + 1) * ∑ i ∈ Finset.univ.erase j, (‖A‖ ^ 3 * ‖v i y‖ + ‖v i y‖ ^ 4)) * ‖fderiv ℝ (v j) y (single k 1)‖ =
          160 * ((J : ℝ) ^ 3 + 1) * (‖fderiv ℝ (v j) y (single k 1)‖ * ∑ i ∈ Finset.univ.erase j, (‖A‖ ^ 3 * ‖v i y‖ + ‖v i y‖ ^ 4)) := by ring
      rw [hstep, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h6, heq]
  linarith only [htri, hm_all]

set_option maxHeartbeats 1600000 in
lemma subcrit_r4_h2_h2_main :
    OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1_H1_R1_H4_R4_H2_R1.H4 := by
  classical
  intro E₀ L₀ hE₀ hL₀ J v φ la τ x ψ Eb hv hEb hL10 hψ hτ horth l t₀ hl ε hε
  -- Handle J = 0 trivially
  rcases eq_or_ne J 0 with rfl | hJne
  · refine ⟨0, fun n _ => ⟨fun _ _ => (0 : ℂ), 0, ⟨contDiff_const, fun _ => ⟨0, rfl⟩, ⟨ContinuousMap.const _ 0, fun _ => by
      filter_upwards with y; simp [fderiv_const]⟩⟩, fun _ => rfl, ?_, ?_, ?_, ?_⟩⟩
    · unfold NLSCritical.energy; simp [fderiv_const]; linarith
    · simp only [norm_zero, zero_pow (by norm_num : 10 ≠ 0), ENNReal.ofReal_zero, lintegral_zero]; exact zero_le
    · have h0 : ∀ t y, ‖FourierTransform.fourierInv (fun ξ => Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
          FourierTransform.fourier ((((∑ j : Fin 0, ψ j n) - (0 : SchwartzMap R3 ℂ)) : SchwartzMap R3 ℂ) : R3 → ℂ) ξ) y‖ ^ 10 = 0 := fun t y => by
        have hz : ((∑ j : Fin 0, ψ j n) - (0 : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ) = 0 := by simp
        rw [hz]
        change ‖Ufree t ((0 : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 10 = 0
        rw [Ufree_schwartz_zero, norm_zero, zero_pow (by norm_num)]
      change ∫ t : ℝ, ∫ y : R3, ‖FourierTransform.fourierInv (fun ξ => Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
          FourierTransform.fourier ((((∑ j : Fin 0, ψ j n) - (0 : SchwartzMap R3 ℂ)) : SchwartzMap R3 ℂ) : R3 → ℂ) ξ) y‖ ^ 10 ≤ ε
      simp_rw [h0, integral_zero]; exact hε.le
    · have hres0 : ∀ t : ℝ, (fun z : R3 => Complex.I * deriv (fun _ => (0 : ℂ)) t + Δ (fun _ : R3 => (0 : ℂ)) z -
          (‖(0 : ℂ)‖ ^ 4 : ℝ) * (0 : ℂ)) = fun _ => (0 : ℂ) := fun t => by
        ext z; rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (fun _ => (0 : ℂ))
          (EuclideanSpace.basisFun (Fin 3) ℝ)]
        simp [deriv_const, iteratedFDeriv_const_of_ne]
      simp_rw [hres0]
      simp [fderiv_const, Real.zero_rpow (by norm_num : (10 / 7 : ℝ) ≠ 0)]
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hJne)
  -- Rescaled nonlinear profiles vn j n t y
  let vn : Fin J → ℕ → ℝ → R3 → ℂ := fun j n t y =>
    ((Real.sqrt (la j n) : ℝ) : ℂ) * v j (la j n ^ 2 * (t - t₀ n - τ j n)) (la j n • (y - x j n))
  have hvn_cd : ∀ j n, ContDiff ℝ ∞ (uncurry (vn j n)) := fun j n =>
    contDiff_const.mul ((hv j).1.1.comp
      ((contDiff_const.mul ((contDiff_fst.sub contDiff_const).sub contDiff_const)).prodMk
        ((contDiff_snd.sub contDiff_const).const_smul (la j n))))
  have hvn_sc : ∀ j n t, ∃ h : SchwartzMap R3 ℂ, vn j n t = (h : R3 → ℂ) := fun j n t => by
    obtain ⟨h0, hh0⟩ := (hv j).1.2.1 (la j n ^ 2 * (t - t₀ n - τ j n))
    obtain ⟨h1, hh1⟩ := schwartz_rescale_translate h0 (hψ j n).1 (x j n)
    refine ⟨h1, funext fun y => ?_⟩
    dsimp only [vn]; rw [hh1 y, ← congrFun hh0 _]
  choose vn_sch hvn_sch using hvn_sc
  -- Pulled-back Schwartz snapshot of Ufree (-(la j n ^ 2 * τ j n)) (φ j) from ψ j n
  have huφ_sc : ∀ j n, ∃ h : SchwartzMap R3 ℂ, ∀ z : R3,
      (h : R3 → ℂ) z = Ufree (-(la j n ^ 2 * τ j n)) (φ j : R3 → ℂ) z := fun j n => by
    have hinv_pos : 0 < (la j n)⁻¹ := inv_pos.mpr (hψ j n).1
    obtain ⟨h1, hh1⟩ := schwartz_rescale_translate (ψ j n) hinv_pos (-(la j n • x j n))
    refine ⟨h1, fun z => ?_⟩
    rw [hh1 z, (hψ j n).2 _]
    have hrew : (la j n)⁻¹ • (z - -(la j n • x j n)) = x j n + (la j n)⁻¹ • z := by
      rw [sub_neg_eq_add, smul_add, inv_smul_smul₀ (hψ j n).1.ne', add_comm]
    rw [hrew]; change ((Real.sqrt (la j n)⁻¹ : ℝ) : ℂ) * Ufree (-(τ j n)) (fun z => ((Real.sqrt (la j n) : ℝ) : ℂ) * (φ j : R3 → ℂ) (la j n • (z - x j n))) (x j n + (la j n)⁻¹ • z) = _
    rw [Ufree_rescale_translate (φ j) (hψ j n).1 (x j n) (-(τ j n)) (x j n + (la j n)⁻¹ • z)]
    have harg : la j n • (x j n + (la j n)⁻¹ • z - x j n) = z := by
      rw [add_sub_cancel_left, smul_inv_smul₀ (hψ j n).1.ne']
    have hmul_t : la j n ^ 2 * -(τ j n) = -(la j n ^ 2 * τ j n) := by ring
    rw [harg, hmul_t, ← mul_assoc, ← Complex.ofReal_mul, Real.sqrt_inv,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (hψ j n).1).ne', Complex.ofReal_one, one_mul]
  choose uφ_sch huφ_sch using huφ_sc
  have hv_snap_sc : ∀ j n, ∃ h : SchwartzMap R3 ℂ, v j (-(la j n ^ 2 * τ j n)) = (h : R3 → ℂ) :=
    fun j n => (hv j).1.2.1 (-(la j n ^ 2 * τ j n))
  choose v_snap hv_snap using hv_snap_sc
  let diff_sch : Fin J → ℕ → SchwartzMap R3 ℂ := fun j n => v_snap j n - uφ_sch j n
  have hdiff_res : ∀ j n y, ((vn_sch j n (t₀ n) - ψ j n : SchwartzMap R3 ℂ) : R3 → ℂ) y =
      ((Real.sqrt (la j n) : ℝ) : ℂ) * (diff_sch j n : R3 → ℂ) (la j n • (y - x j n)) := fun j n y => by
    change (vn_sch j n (t₀ n) : R3 → ℂ) y - (ψ j n : R3 → ℂ) y = _
    rw [← congrFun (hvn_sch j n (t₀ n)) y, (hψ j n).2 y]
    change vn j n (t₀ n) y - Ufree (-(τ j n)) (fun z => ((Real.sqrt (la j n) : ℝ) : ℂ) * (φ j : R3 → ℂ) (la j n • (z - x j n))) y = _
    rw [Ufree_rescale_translate (φ j) (hψ j n).1 (x j n) (-(τ j n)) y]
    dsimp only [vn, diff_sch]
    have ht1 : la j n ^ 2 * (t₀ n - t₀ n - τ j n) = -(la j n ^ 2 * τ j n) := by ring
    have ht2 : la j n ^ 2 * -(τ j n) = -(la j n ^ 2 * τ j n) := by ring
    rw [ht1, ht2]
    change ((Real.sqrt (la j n) : ℝ) : ℂ) * v j (-(la j n ^ 2 * τ j n)) (la j n • (y - x j n)) -
        ((Real.sqrt (la j n) : ℝ) : ℂ) * Ufree (-(la j n ^ 2 * τ j n)) (φ j : R3 → ℂ) (la j n • (y - x j n)) =
      ((Real.sqrt (la j n) : ℝ) : ℂ) * ((v_snap j n : R3 → ℂ) (la j n • (y - x j n)) -
        (uφ_sch j n : R3 → ℂ) (la j n • (y - x j n)))
    rw [← congrFun (hv_snap j n) _, huφ_sch j n _]; ring
  -- Part 1: Initial data matching (both energy and free L^10)
  have hdiff_small : ∀ j : Fin J, ∀ δ > (0 : ℝ), ∃ N, ∀ n ≥ N,
      NLSCritical.energy ((vn_sch j n (t₀ n) - ψ j n : SchwartzMap R3 ℂ) : R3 → ℂ) ≤ δ ∧
      ∫ t : ℝ, ∫ y : R3, ‖Ufree t ((ψ j n - vn_sch j n (t₀ n) : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 10 ≤ δ := by
    intro j δ hδ
    have hE_eq : ∀ n, NLSCritical.energy ((vn_sch j n (t₀ n) - ψ j n : SchwartzMap R3 ℂ) : R3 → ℂ) =
        NLSCritical.energy ((diff_sch j n : SchwartzMap R3 ℂ) : R3 → ℂ) := fun n =>
      energy_rescale_translate_eq (diff_sch j n) (vn_sch j n (t₀ n) - ψ j n) (hψ j n).1 (x j n) (hdiff_res j n)
    have hL10_eq : ∀ n, ∫ t : ℝ, ∫ y : R3, ‖Ufree t ((ψ j n - vn_sch j n (t₀ n) : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 10 =
        ∫ s : ℝ, ∫ z : R3, ‖Ufree s (diff_sch j n : R3 → ℂ) z‖ ^ 10 := fun n => by
      have hneg : ∀ t y, ‖Ufree t ((ψ j n - vn_sch j n (t₀ n) : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 10 =
          ‖Ufree t ((vn_sch j n (t₀ n) - ψ j n : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 10 := fun t y => by
        rw [Ufree_schwartz_sub, Ufree_schwartz_sub, ← neg_sub, norm_neg]
      simp_rw [hneg]
      have hfn : ((vn_sch j n (t₀ n) - ψ j n : SchwartzMap R3 ℂ) : R3 → ℂ) =
          fun z => ((Real.sqrt (la j n) : ℝ) : ℂ) * (diff_sch j n : R3 → ℂ) (la j n • (z - x j n)) :=
        funext (hdiff_res j n)
      simp_rw [hfn]
      exact Ufree_L10_rescale_translate_eq (diff_sch j n) (hψ j n).1 (x j n)
    have hdiff_fun : ∀ n, ((diff_sch j n : SchwartzMap R3 ℂ) : R3 → ℂ) =
        v j (-(la j n ^ 2 * τ j n)) - Ufree (-(la j n ^ 2 * τ j n)) (φ j : R3 → ℂ) := fun n => by
      ext z; change (v_snap j n : R3 → ℂ) z - (uφ_sch j n : R3 → ℂ) z = _
      rw [← congrFun (hv_snap j n) z, huφ_sch j n z]; rfl
    rcases hτ j with hτ0 | ⟨hdiv, hscat⟩ | ⟨hdiv, hscat⟩
    · refine ⟨0, fun n _ => ?_⟩
      have hzero : diff_sch j n = 0 := by
        ext z; change (v_snap j n : R3 → ℂ) z - (uφ_sch j n : R3 → ℂ) z = 0
        rw [← congrFun (hv_snap j n) z, huφ_sch j n z, (hτ0 n).1, mul_zero, neg_zero, (hτ0 n).2 z]
        unfold Ufree; rw [U_zero_eq_self (φ j) z, sub_self]
      rw [hE_eq n, hL10_eq n, hzero]
      constructor
      · unfold NLSCritical.energy; have h0 : ((0 : SchwartzMap R3 ℂ) : R3 → ℂ) = fun _ => 0 := rfl
        rw [h0]; simp [fderiv_const]; exact hδ.le
      · have h0 : ∀ s z, ‖Ufree s ((0 : SchwartzMap R3 ℂ) : R3 → ℂ) z‖ ^ 10 = 0 := fun s z => by
          rw [Ufree_schwartz_zero, norm_zero, zero_pow (by norm_num)]
        simp_rw [h0, integral_zero]; exact hδ.le
    · obtain ⟨T, hT⟩ := hscat δ hδ
      obtain ⟨N, hN⟩ := hdiv T
      refine ⟨N, fun n hn => ?_⟩
      rw [hE_eq n, hL10_eq n, hdiff_fun n]
      exact hT (-(la j n ^ 2 * τ j n)) (by linarith [hN n hn])
    · obtain ⟨T, hT⟩ := hscat δ hδ
      obtain ⟨N, hN⟩ := hdiv T
      refine ⟨N, fun n hn => ?_⟩
      rw [hE_eq n, hL10_eq n, hdiff_fun n]
      exact hT (-(la j n ^ 2 * τ j n)) (by linarith [hN n hn])
  have hN_init_ex : ∃ N, ∀ n ≥ N,
      ∫ t : ℝ, ∫ y : R3, ‖Ufree t (((∑ j : Fin J, ψ j n) - (∑ j : Fin J, vn_sch j n (t₀ n)) : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 10 ≤ ε := by
    have hper : ∀ j : Fin J, ∃ N, ∀ n ≥ N,
        ∫ t : ℝ, ∫ y : R3, ‖Ufree t ((ψ j n - vn_sch j n (t₀ n) : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 10 ≤ ε / ((J : ℝ) ^ 10) := fun j => by
      obtain ⟨N, hN⟩ := hdiff_small j (ε / (J : ℝ) ^ 10) (by positivity)
      exact ⟨N, fun n hn => (hN n hn).2⟩
    choose Nj hNj using hper
    refine ⟨Finset.univ.sup Nj, fun n hn => ?_⟩
    have hsum_eq : (∑ j : Fin J, ψ j n) - (∑ j : Fin J, vn_sch j n (t₀ n)) =
        ∑ j : Fin J, (ψ j n - vn_sch j n (t₀ n)) := by rw [Finset.sum_sub_distrib]
    rw [hsum_eq]
    refine (Ufree_L10_sum_le fun j => ψ j n - vn_sch j n (t₀ n)).trans ?_
    have hsum_le : ∑ j : Fin J, ∫ t : ℝ, ∫ y : R3, ‖Ufree t ((ψ j n - vn_sch j n (t₀ n) : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 10 ≤
        ∑ _j : Fin J, (ε / (J : ℝ) ^ 10) :=
      Finset.sum_le_sum fun j _ => hNj j n (le_trans (Finset.le_sup (Finset.mem_univ j)) hn)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
    calc (J : ℝ) ^ 9 * ∑ j : Fin J, ∫ t : ℝ, ∫ y : R3, ‖Ufree t ((ψ j n - vn_sch j n (t₀ n) : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 10
        ≤ (J : ℝ) ^ 9 * ((J : ℝ) * (ε / (J : ℝ) ^ 10)) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ε := by field_simp [hJ_pos.ne']
  obtain ⟨N_init, hN_init⟩ := hN_init_ex
  -- Part 2: Energy bound energy (∑ vn_sch j n (t₀ n)) ≤ 2 * E₀
  have hN_E_ex : ∃ N, ∀ n ≥ N, NLSCritical.energy ((∑ j : Fin J, vn_sch j n (t₀ n) : SchwartzMap R3 ℂ) : R3 → ℂ) ≤ 2 * E₀ := by
    set δ_E : ℝ := E₀ / (10 ^ 12 * ((J : ℝ) ^ 6 + 1))
    have hδE_pos : 0 < δ_E := by positivity
    have hper : ∀ j : Fin J, ∃ N, ∀ n ≥ N,
        NLSCritical.energy ((vn_sch j n (t₀ n) - ψ j n : SchwartzMap R3 ℂ) : R3 → ℂ) ≤ δ_E := fun j => by
      obtain ⟨N, hN⟩ := hdiff_small j δ_E hδE_pos
      exact ⟨N, fun n hn => (hN n hn).1⟩
    choose Nj_E hNj_E using hper
    set N_e1 : ℕ := Finset.univ.sup Nj_E
    have hE_vn : ∀ j n, NLSCritical.energy (vn_sch j n (t₀ n) : R3 → ℂ) ≤ Eb j := fun j n => by
      have hsc : ∀ y, (vn_sch j n (t₀ n) : R3 → ℂ) y =
          ((Real.sqrt (la j n) : ℝ) : ℂ) * (v_snap j n : R3 → ℂ) (la j n • (y - x j n)) := fun y => by
        rw [← congrFun (hvn_sch j n (t₀ n)) y]; dsimp only [vn]
        have ht1 : la j n ^ 2 * (t₀ n - t₀ n - τ j n) = -(la j n ^ 2 * τ j n) := by ring
        rw [ht1, hv_snap j n]
      rw [energy_rescale_translate_eq (v_snap j n) (vn_sch j n (t₀ n)) (hψ j n).1 (x j n) hsc, ← hv_snap j n]
      exact (hv j).2.2.1 _
    have hE_ψ_le : ∀ j n, N_e1 ≤ n → NLSCritical.energy (ψ j n : R3 → ℂ) ≤ (5 / 4 : ℝ) * Eb j + 10 ^ 9 * δ_E := fun j n hn => by
      have heq : ψ j n = vn_sch j n (t₀ n) + -(vn_sch j n (t₀ n) - ψ j n) := by abel
      rw [heq]
      have h1 := energy_add_weighted (vn_sch j n (t₀ n)) (-(vn_sch j n (t₀ n) - ψ j n))
      rw [energy_neg_schwartz] at h1
      have h2 := hE_vn j n
      have h3 := hNj_E j n (le_trans (Finset.le_sup (Finset.mem_univ j)) hn)
      linarith only [h1, h2, h3]
    set E_max : ℝ := 2 * E₀ + 10 ^ 9 * δ_E + 1
    have hEmax_pos : 0 < E_max := by positivity
    have hEb_nn : ∀ j : Fin J, 0 ≤ Eb j := fun j => (energy_nonneg_schwartz (vn_sch j 0 (t₀ 0))).trans (hE_vn j 0)
    have hEb_le_E0 : ∀ j : Fin J, Eb j ≤ E₀ := fun j =>
      (Finset.single_le_sum (fun i _ => hEb_nn i) (Finset.mem_univ j)).trans hEb
    have hψ_shift : ∀ j n, 0 < la j (n + N_e1) ∧ ∀ y, (ψ j (n + N_e1) : R3 → ℂ) y =
        Ufree (-(τ j (n + N_e1))) (fun z => ((Real.sqrt (la j (n + N_e1)) : ℝ) : ℂ) * φ j (la j (n + N_e1) • (z - x j (n + N_e1)))) y :=
      fun j n => hψ j (n + N_e1)
    have hτ_shift : ∀ j, (∀ n, τ j (n + N_e1) = 0) ∨
        (∀ M : ℝ, ∃ N, ∀ n ≥ N, M ≤ la j (n + N_e1) ^ 2 * τ j (n + N_e1)) ∨
        (∀ M : ℝ, ∃ N, ∀ n ≥ N, la j (n + N_e1) ^ 2 * τ j (n + N_e1) ≤ -M) := fun j => by
      rcases hτ j with h0 | ⟨hd, _⟩ | ⟨hd, _⟩
      · exact Or.inl fun n => (h0 (n + N_e1)).1
      · refine Or.inr (Or.inl fun M => ?_); obtain ⟨N, hN⟩ := hd M
        exact ⟨N, fun n hn => hN (n + N_e1) (by omega)⟩
      · refine Or.inr (Or.inr fun M => ?_); obtain ⟨N, hN⟩ := hd M
        exact ⟨N, fun n hn => by linarith [hN (n + N_e1) (by omega)]⟩
    have horth_shift : ∀ i j, i ≠ j →
        OrthPair (fun n => la i (n + N_e1)) (fun n => la j (n + N_e1))
          (fun n => x i (n + N_e1)) (fun n => x j (n + N_e1))
          (fun n => τ i (n + N_e1)) (fun n => τ j (n + N_e1)) := fun i j hij M => by
      obtain ⟨N, hN⟩ := horth i j hij M
      exact ⟨N, fun n hn => hN (n + N_e1) (by omega)⟩
    have hE_shift : ∀ j n, NLSCritical.energy (ψ j (n + N_e1) : R3 → ℂ) ≤ E_max := fun j n => by
      have h1 := hE_ψ_le j (n + N_e1) (Nat.le_add_left N_e1 n)
      have h2 := hEb_le_E0 j
      dsimp only [E_max]; linarith only [h1, h2, hE₀]
    obtain ⟨N_dec, hN_dec⟩ := energy_sum_orth_profiles_le E_max hEmax_pos φ
      (fun j n => la j (n + N_e1)) (fun j n => x j (n + N_e1)) (fun j n => τ j (n + N_e1))
      (fun j n => ψ j (n + N_e1)) hψ_shift hτ_shift horth_shift hE_shift Finset.univ (E₀ / 16) (by positivity)
    refine ⟨N_e1 + N_dec, fun n hn => ?_⟩
    set m : ℕ := n - N_e1
    have hmn : m + N_e1 = n := Nat.sub_add_cancel (by omega)
    have hsum_ψ := hN_dec m (by omega)
    rw [hmn] at hsum_ψ
    have hsum_Eψ : ∑ j : Fin J, NLSCritical.energy (ψ j n : R3 → ℂ) ≤ (5 / 4 : ℝ) * E₀ + (J : ℝ) * (10 ^ 9 * δ_E) := by
      have h1 : ∑ j : Fin J, NLSCritical.energy (ψ j n : R3 → ℂ) ≤
          ∑ j : Fin J, ((5 / 4 : ℝ) * Eb j + 10 ^ 9 * δ_E) :=
        Finset.sum_le_sum fun j _ => hE_ψ_le j n (by omega)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      linarith only [h1, hEb]
    have hsum_diff : NLSCritical.energy ((∑ j : Fin J, (vn_sch j n (t₀ n) - ψ j n) : SchwartzMap R3 ℂ) : R3 → ℂ) ≤
        ((J : ℝ) ^ 5 + 1) * ((J : ℝ) * δ_E) := by
      refine (energy_sum_le fun j => vn_sch j n (t₀ n) - ψ j n).trans ?_
      have h1 : ∑ j : Fin J, NLSCritical.energy ((vn_sch j n (t₀ n) - ψ j n : SchwartzMap R3 ℂ) : R3 → ℂ) ≤
          ∑ _j : Fin J, δ_E := Finset.sum_le_sum fun j _ => hNj_E j n (le_trans (Finset.le_sup (Finset.mem_univ j)) (by omega))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hrew : (∑ j : Fin J, vn_sch j n (t₀ n)) = (∑ j : Fin J, ψ j n) + (∑ j : Fin J, (vn_sch j n (t₀ n) - ψ j n)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by abel
    rw [hrew]
    have htot := energy_add_weighted (∑ j : Fin J, ψ j n) (∑ j : Fin J, (vn_sch j n (t₀ n) - ψ j n))
    have hsmall_term : (5 / 4 : ℝ) * ((J : ℝ) * (10 ^ 9 * δ_E)) + 10 ^ 9 * (((J : ℝ) ^ 5 + 1) * ((J : ℝ) * δ_E)) ≤ E₀ / 16 := by
      have h1 : (5 / 4 : ℝ) * ((J : ℝ) * (10 ^ 9 * δ_E)) + 10 ^ 9 * (((J : ℝ) ^ 5 + 1) * ((J : ℝ) * δ_E)) =
          10 ^ 9 * ((J : ℝ) ^ 6 + (9 / 4 : ℝ) * (J : ℝ)) * δ_E := by ring
      rw [h1]
      have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hJne
      have hJle : (J : ℝ) ≤ (J : ℝ) ^ 6 := le_self_pow₀ hJ1 (by norm_num)
      have hfac : 10 ^ 9 * ((J : ℝ) ^ 6 + (9 / 4 : ℝ) * (J : ℝ)) ≤ 4 * 10 ^ 9 * ((J : ℝ) ^ 6 + 1) := by linarith
      have hm := mul_le_mul_of_nonneg_right hfac hδE_pos.le
      have heq : 4 * 10 ^ 9 * ((J : ℝ) ^ 6 + 1) * δ_E = E₀ / 250 := by
        dsimp only [δ_E]; have hne : ((J : ℝ) ^ 6 + 1) ≠ 0 := by positivity
        field_simp [hne]; norm_num
      linarith only [hm, heq, hE₀]
    linarith only [htot, hsum_ψ, hsum_Eψ, hsum_diff, hsmall_term, hE₀]
  obtain ⟨N_E, hN_E⟩ := hN_E_ex
  -- Continuous v j and ∂_k v j on ℝ × R3, plus per-profile L^{10} and L^{10/3} lintegral bounds
  have hv_cont : ∀ j : Fin J, Continuous (fun p : ℝ × R3 => v j p.1 p.2) := fun j => (hv j).1.1.continuous
  have hdv_cont : ∀ (j : Fin J) (k : Fin 3), Continuous (fun p : ℝ × R3 => fderiv ℝ (v j p.1) p.2 (single k 1)) := fun j k => by
    have hcd := (hv j).1.1
    have hfderiv_eq : ∀ p : ℝ × R3, fderiv ℝ (v j p.1) p.2 (single k 1) =
        fderiv ℝ (uncurry (v j)) p (0, single k 1) := fun p => by
      have h1 : (v j p.1) = (uncurry (v j)) ∘ (fun z : R3 => (p.1, z)) := rfl
      have haff : HasFDerivAt (fun z : R3 => (p.1, z)) (ContinuousLinearMap.inr ℝ ℝ R3) p.2 :=
        (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
      have hcomp := ((hcd.differentiable (by simp)) p).hasFDerivAt.comp p.2 haff
      rw [h1, hcomp.fderiv]; rfl
    simp_rw [hfderiv_eq]
    exact (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), single k 1)).continuous.comp
      ((hcd.fderiv_right (m := 1) (by change (((1 + 1 : ℕ∞)) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞); exact WithTop.coe_le_coe.mpr le_top)).continuous)
  have hv_L10_j : ∀ j : Fin J, ∫⁻ q : ℝ × R3, ENNReal.ofReal (‖v j q.1 q.2‖ ^ 10) ∂μST ≤ ENNReal.ofReal L₀ := fun j =>
    (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j)).trans hL10
  have hMg_ex : ∀ j : Fin J, ∃ M : ℝ, 0 ≤ M ∧
      ∑ k : Fin 3, ∫⁻ q : ℝ × R3, ENNReal.ofReal (‖fderiv ℝ (v j q.1) q.2 (single k 1)‖ ^ (10 / 3 : ℝ)) ∂μST ≤ ENNReal.ofReal M := fun j => by
    obtain ⟨M, hM⟩ := (hv j).2.2.2
    exact ⟨max M 0, le_max_right _ _, hM.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩
  choose Mg hMg_nn hMg_le using hMg_ex
  have hMg_k : ∀ (j : Fin J) (k : Fin 3),
      ∫⁻ q : ℝ × R3, ENNReal.ofReal (‖fderiv ℝ (v j q.1) q.2 (single k 1)‖ ^ (10 / 3 : ℝ)) ∂μST ≤ ENNReal.ofReal (Mg j) :=
    fun j k => (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ k)).trans (hMg_le j)
  -- Helper: Integrable for rescaled ‖vn j n‖^10 and ‖∂_k vn j n‖^(10/3) on μST
  have hvn_c : ∀ j n, Continuous (fun p : ℝ × R3 => vn j n p.1 p.2) := fun j n => (hvn_cd j n).continuous
  have hdvn_eq : ∀ (j : Fin J) (n : ℕ) (p : ℝ × R3) (k : Fin 3),
      fderiv ℝ (vn j n p.1) p.2 (single k 1) =
        ((Real.sqrt (la j n) : ℝ) : ℂ) * (la j n : ℂ) *
          fderiv ℝ (v j (la j n ^ 2 * (p.1 - t₀ n - τ j n))) (la j n • (p.2 - x j n)) (single k 1) := fun j n p k => by
    have hdiff : Differentiable ℝ (v j (la j n ^ 2 * (p.1 - t₀ n - τ j n))) :=
      ((hv j).1.1.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    exact fderiv_rescale_translate_dir hdiff ((Real.sqrt (la j n) : ℝ) : ℂ) (la j n) (x j n) p.2 (single k 1)
  have hdvn_c : ∀ (j : Fin J) (n : ℕ) (k : Fin 3), Continuous (fun p : ℝ × R3 => fderiv ℝ (vn j n p.1) p.2 (single k 1)) := fun j n k => by
    simp_rw [hdvn_eq j n _ k]
    exact continuous_const.mul ((hdv_cont j k).comp
      ((continuous_const.mul ((continuous_fst.sub continuous_const).sub continuous_const)).prodMk
        ((continuous_snd.sub continuous_const).const_smul (la j n))))
  have hvn_10_int : ∀ j n, Integrable (fun p : ℝ × R3 => ‖vn j n p.1 p.2‖ ^ 10) μST := fun j n => by
    have h1 : Integrable (fun q : ℝ × R3 => ‖v j q.1 q.2‖ ^ 10) μST := by
      refine ⟨((hv_cont j).norm.pow 10).measurable.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (of_forall fun _ => by positivity)]
      exact lt_of_le_of_lt (hv_L10_j j) ENNReal.ofReal_lt_top
    have hr := integral_spacetime_rescale (fun q : ℝ × R3 => ‖v j q.1 q.2‖ ^ 10) ((hv_cont j).norm.pow 10).measurable (fun _ => pow_nonneg (norm_nonneg _) 10) h1 (hψ j n).1 (t₀ n) (τ j n) (x j n)
    refine hr.1.congr (of_forall fun p => ?_)
    dsimp only [vn]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr (hψ j n).1), mul_pow]
    have hsq : Real.sqrt (la j n) ^ 10 = la j n ^ 5 := by
      calc Real.sqrt (la j n) ^ 10 = (Real.sqrt (la j n) ^ 2) ^ 5 := by ring
        _ = la j n ^ 5 := by rw [Real.sq_sqrt (hψ j n).1.le]
    rw [hsq]
  have hdvn_103_int : ∀ (j : Fin J) (n : ℕ) (k : Fin 3),
      Integrable (fun p : ℝ × R3 => ‖fderiv ℝ (vn j n p.1) p.2 (single k 1)‖ ^ (10 / 3 : ℝ)) μST := fun j n k => by
    have h1 : Integrable (fun q : ℝ × R3 => ‖fderiv ℝ (v j q.1) q.2 (single k 1)‖ ^ (10 / 3 : ℝ)) μST := by
      refine ⟨((hdv_cont j k).norm.measurable.pow_const (10 / 3 : ℝ)).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (of_forall fun _ => by positivity)]
      exact lt_of_le_of_lt (hMg_k j k) ENNReal.ofReal_lt_top
    have hr := integral_spacetime_rescale _ ((hdv_cont j k).norm.measurable.pow_const (10 / 3 : ℝ))
      (fun _ => by positivity) h1 (hψ j n).1 (t₀ n) (τ j n) (x j n)
    refine hr.1.congr (of_forall fun p => ?_)
    dsimp only; have hlj_p := (hψ j n).1
    rw [hdvn_eq j n p k, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.mpr (hψ j n).1), abs_of_pos (hψ j n).1,
      Real.mul_rpow (by positivity) (norm_nonneg _)]
    have hsq : (Real.sqrt (la j n) * la j n) ^ (10 / 3 : ℝ) = la j n ^ 5 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one (hψ j n).1.ne', ← Real.rpow_mul (hψ j n).1.le]; norm_num
    rw [hsq]
  -- Part 3: Spacetime L^10 bound ≤ 2 * L₀
  have hN_L10_ex : ∃ N, ∀ n ≥ N,
      ∫⁻ p : ℝ × R3, ENNReal.ofReal (‖∑ j : Fin J, vn j n p.1 p.2‖ ^ 10) ∂μST ≤ ENNReal.ofReal (2 * L₀) := by
    set C10 : ℝ := 2000 * ((J : ℝ) ^ 8 + 1)
    have hC10_pos : 0 < C10 := by positivity
    set tgt10 : ℝ := L₀ / (2 * C10 * ((J : ℝ) ^ 2 + 1))
    have htgt10 : 0 < tgt10 := by positivity
    have hpair : ∀ p : Fin J × Fin J, ∃ N, ∀ n ≥ N, p.1 ≠ p.2 →
        ∫⁻ q : ℝ × R3, ENNReal.ofReal (‖vn p.1 n q.1 q.2‖ ^ 9 * ‖vn p.2 n q.1 q.2‖) ∂μST ≤ ENNReal.ofReal tgt10 := by
      intro ⟨i, j⟩
      by_cases hij : i = j
      · exact ⟨0, fun _ _ hne => absurd hij hne⟩
      have hpq : ((10 / 9 : ℝ)).HolderConjugate 10 := by rw [Real.holderConjugate_iff]; norm_num
      have hF_le : ∫⁻ q : ℝ × R3, ENNReal.ofReal ((‖v i q.1 q.2‖ ^ 9) ^ (10 / 9 : ℝ)) ∂μST ≤ ENNReal.ofReal L₀ := by
        have hpt : ∀ q : ℝ × R3, (‖v i q.1 q.2‖ ^ 9) ^ (10 / 9 : ℝ) = ‖v i q.1 q.2‖ ^ 10 := fun q => by
          rw [← Real.rpow_natCast ‖v i q.1 q.2‖ 9, ← Real.rpow_mul (norm_nonneg _)]; norm_num
        simp_rw [hpt]; exact hv_L10_j i
      have hG_le : ∫⁻ q : ℝ × R3, ENNReal.ofReal (‖v j q.1 q.2‖ ^ (10 : ℝ)) ∂μST ≤ ENNReal.ofReal L₀ := by
        simp_rw [Real.rpow_ofNat]; exact hv_L10_j j
      have hlim := spacetime_orth_prod_tendsto_zero (fun q => ‖v i q.1 q.2‖ ^ 9) (fun q => ‖v j q.1 q.2‖)
        ((hv_cont i).norm.pow 9) (hv_cont j).norm (fun _ => by positivity) (fun _ => norm_nonneg _)
        hpq hL₀.le hL₀.le hF_le hG_le (la i) (la j) (τ i) (τ j) t₀ (x i) (x j)
        (fun n => (hψ i n).1) (fun n => (hψ j n).1) (horth i j hij)
      rw [Metric.tendsto_atTop] at hlim
      obtain ⟨N, hN⟩ := hlim tgt10 htgt10
      refine ⟨N, fun n hn _ => ?_⟩
      have h1 := hN n hn
      have hli_p := (hψ i n).1; have hlj_p := (hψ j n).1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => by positivity)] at h1
      have hcongr : ∀ q : ℝ × R3, ‖vn i n q.1 q.2‖ ^ 9 * ‖vn j n q.1 q.2‖ =
          (la i n ^ (5 / (10 / 9 : ℝ)) * ‖v i (la i n ^ 2 * (q.1 - t₀ n - τ i n)) (la i n • (q.2 - x i n))‖ ^ 9) *
          (la j n ^ (5 / (10 : ℝ)) * ‖v j (la j n ^ 2 * (q.1 - t₀ n - τ j n)) (la j n • (q.2 - x j n))‖) := fun q => by
        dsimp only [vn]
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (Real.sqrt_pos.mpr (hψ i n).1), abs_of_pos (Real.sqrt_pos.mpr (hψ j n).1), mul_pow]
        have hs1 : Real.sqrt (la i n) ^ 9 = la i n ^ (5 / (10 / 9 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (la i n ^ (1 / 2 : ℝ)) 9, ← Real.rpow_mul (hψ i n).1.le]; norm_num
        have hs2 : Real.sqrt (la j n) = la j n ^ (5 / (10 : ℝ)) := by rw [Real.sqrt_eq_rpow]; norm_num
        rw [hs1, hs2]
      have hpr_int : Integrable (fun q : ℝ × R3 => ‖vn i n q.1 q.2‖ ^ 9 * ‖vn j n q.1 q.2‖) μST := by
        refine ((hvn_10_int i n).add (hvn_10_int j n)).mono' (((hvn_c i n).norm.pow 9).mul (hvn_c j n).norm).aestronglyMeasurable
          (of_forall fun q => by
            rw [Real.norm_of_nonneg (by positivity)]
            have hy := Real.young_inequality_of_nonneg (pow_nonneg (norm_nonneg (vn i n q.1 q.2)) 9) (norm_nonneg (vn j n q.1 q.2)) hpq
            have h9 : (‖vn i n q.1 q.2‖ ^ 9) ^ (10 / 9 : ℝ) = ‖vn i n q.1 q.2‖ ^ 10 := by
              rw [← Real.rpow_natCast ‖vn i n q.1 q.2‖ 9, ← Real.rpow_mul (norm_nonneg _)]; norm_num
            rw [h9, Real.rpow_ofNat] at hy; simp only [Pi.add_apply]
            linarith only [hy, pow_nonneg (norm_nonneg (vn i n q.1 q.2)) 10, pow_nonneg (norm_nonneg (vn j n q.1 q.2)) 10])
      rw [← ofReal_integral_eq_lintegral_ofReal hpr_int (of_forall fun _ => by positivity)]
      simp_rw [hcongr]
      exact ENNReal.ofReal_le_ofReal h1.le
    choose Np hNp using hpair
    refine ⟨Finset.univ.sup Np, fun n hn => ?_⟩
    have hdiag : ∀ j : Fin J, ∫⁻ q : ℝ × R3, ENNReal.ofReal (‖vn j n q.1 q.2‖ ^ 10) ∂μST =
        ∫⁻ q : ℝ × R3, ENNReal.ofReal (‖v j q.1 q.2‖ ^ 10) ∂μST := fun j => by
      have hpt : (fun q : ℝ × R3 => ENNReal.ofReal (‖vn j n q.1 q.2‖ ^ 10)) =
          fun q => ENNReal.ofReal (la j n ^ 5) * ENNReal.ofReal (‖v j (la j n ^ 2 * (q.1 - t₀ n - τ j n)) (la j n • (q.2 - x j n))‖ ^ 10) := by
        ext q; dsimp only [vn]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr (hψ j n).1), mul_pow]
        have hsq : Real.sqrt (la j n) ^ 10 = la j n ^ 5 := by
          calc Real.sqrt (la j n) ^ 10 = (Real.sqrt (la j n) ^ 2) ^ 5 := by ring
            _ = la j n ^ 5 := by rw [Real.sq_sqrt (hψ j n).1.le]
        have hlj_p := (hψ j n).1
        rw [hsq, ENNReal.ofReal_mul (by positivity)]
      rw [hpt]
      exact lintegral_spacetime_rescale (fun q => ENNReal.ofReal (‖v j q.1 q.2‖ ^ 10))
        ((hv_cont j).norm.pow 10).measurable.ennreal_ofReal (hψ j n).1 (t₀ n) (τ j n) (x j n)
    have hpt_le : ∀ q : ℝ × R3, ENNReal.ofReal (‖∑ j : Fin J, vn j n q.1 q.2‖ ^ 10) ≤
        (∑ j : Fin J, ENNReal.ofReal (‖vn j n q.1 q.2‖ ^ 10)) +
        ENNReal.ofReal C10 * ∑ j : Fin J, ∑ i ∈ Finset.univ.erase j,
          (ENNReal.ofReal (‖vn j n q.1 q.2‖ ^ 9 * ‖vn i n q.1 q.2‖) +
           ENNReal.ofReal (‖vn i n q.1 q.2‖ ^ 9 * ‖vn j n q.1 q.2‖)) := fun q => by
      have hc := norm_sum_pow10_cross_le fun j : Fin J => vn j n q.1 q.2
      refine (ENNReal.ofReal_le_ofReal hc).trans ?_
      rw [ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => by positivity) (by positivity),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ENNReal.ofReal_mul hC10_pos.le,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)]
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) zero_le)
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity), mul_comm ‖vn j n q.1 q.2‖ (‖vn i n q.1 q.2‖ ^ 9)]
    refine (lintegral_mono hpt_le).trans ?_
    rw [lintegral_add_left (Finset.measurable_sum _ fun j _ => ((hvn_c j n).norm.measurable.pow_const 10).ennreal_ofReal),
      lintegral_finset_sum _ (fun j _ => ((hvn_c j n).norm.measurable.pow_const 10).ennreal_ofReal),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finset_sum _ (fun j _ => Finset.measurable_sum _ fun i _ =>
        show Measurable (fun q : ℝ × R3 => ENNReal.ofReal (‖vn j n q.1 q.2‖ ^ 9 * ‖vn i n q.1 q.2‖) +
            ENNReal.ofReal (‖vn i n q.1 q.2‖ ^ 9 * ‖vn j n q.1 q.2‖)) from
          (((hvn_c j n).norm.measurable.pow_const 9).mul (hvn_c i n).norm.measurable).ennreal_ofReal.add
            (((hvn_c i n).norm.measurable.pow_const 9).mul (hvn_c j n).norm.measurable).ennreal_ofReal)]
    have hsum_d : ∑ j : Fin J, ∫⁻ q : ℝ × R3, ENNReal.ofReal (‖vn j n q.1 q.2‖ ^ 10) ∂μST ≤ ENNReal.ofReal L₀ := by
      simp_rw [hdiag]; exact hL10
    have hsum_c : ENNReal.ofReal C10 * ∑ j : Fin J, ∫⁻ q : ℝ × R3, ∑ i ∈ Finset.univ.erase j,
        (ENNReal.ofReal (‖vn j n q.1 q.2‖ ^ 9 * ‖vn i n q.1 q.2‖) +
         ENNReal.ofReal (‖vn i n q.1 q.2‖ ^ 9 * ‖vn j n q.1 q.2‖)) ∂μST ≤ ENNReal.ofReal L₀ := by
      have hinner_j : ∀ j : Fin J, ∫⁻ q : ℝ × R3, ∑ i ∈ Finset.univ.erase j,
          (ENNReal.ofReal (‖vn j n q.1 q.2‖ ^ 9 * ‖vn i n q.1 q.2‖) +
           ENNReal.ofReal (‖vn i n q.1 q.2‖ ^ 9 * ‖vn j n q.1 q.2‖)) ∂μST ≤
          ENNReal.ofReal ((J : ℝ) * (2 * tgt10)) := fun j => by
        rw [lintegral_finset_sum _ (fun i _ =>
          show Measurable (fun q : ℝ × R3 => ENNReal.ofReal (‖vn j n q.1 q.2‖ ^ 9 * ‖vn i n q.1 q.2‖) +
              ENNReal.ofReal (‖vn i n q.1 q.2‖ ^ 9 * ‖vn j n q.1 q.2‖)) from
            (((hvn_c j n).norm.measurable.pow_const 9).mul (hvn_c i n).norm.measurable).ennreal_ofReal.add
              (((hvn_c i n).norm.measurable.pow_const 9).mul (hvn_c j n).norm.measurable).ennreal_ofReal)]
        have h1 : ∑ i ∈ Finset.univ.erase j, ∫⁻ q : ℝ × R3,
            (ENNReal.ofReal (‖vn j n q.1 q.2‖ ^ 9 * ‖vn i n q.1 q.2‖) +
             ENNReal.ofReal (‖vn i n q.1 q.2‖ ^ 9 * ‖vn j n q.1 q.2‖)) ∂μST ≤
            ∑ _i ∈ Finset.univ.erase j, ENNReal.ofReal (2 * tgt10) := Finset.sum_le_sum fun i hi => by
          have hne : i ≠ j := (Finset.mem_erase.mp hi).1
          rw [lintegral_add_left ((show Measurable (fun q : ℝ × R3 => ‖vn j n q.1 q.2‖ ^ 9 * ‖vn i n q.1 q.2‖) from ((hvn_c j n).norm.measurable.pow_const 9).mul (hvn_c i n).norm.measurable).ennreal_ofReal)]
          have ha := hNp (j, i) n (le_trans (Finset.le_sup (Finset.mem_univ (j, i))) hn) hne.symm
          have hb := hNp (i, j) n (le_trans (Finset.le_sup (Finset.mem_univ (i, j))) hn) hne
          refine (add_le_add ha hb).trans ?_
          rw [← ENNReal.ofReal_add htgt10.le htgt10.le, two_mul]
        refine h1.trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
        have hcard : (Finset.univ.erase j).card ≤ J := by
          calc (Finset.univ.erase j).card ≤ (Finset.univ : Finset (Fin J)).card := Finset.card_le_card (Finset.erase_subset _ _)
            _ = J := Fintype.card_fin J
        exact_mod_cast hcard
      have htot_c : ∑ j : Fin J, ∫⁻ q : ℝ × R3, ∑ i ∈ Finset.univ.erase j,
          (ENNReal.ofReal (‖vn j n q.1 q.2‖ ^ 9 * ‖vn i n q.1 q.2‖) +
           ENNReal.ofReal (‖vn i n q.1 q.2‖ ^ 9 * ‖vn j n q.1 q.2‖)) ∂μST ≤
          ENNReal.ofReal ((J : ℝ) ^ 2 * (2 * tgt10)) := by
        refine (Finset.sum_le_sum fun j _ => hinner_j j).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
      refine (mul_le_mul_of_nonneg_left htot_c zero_le).trans ?_
      rw [← ENNReal.ofReal_mul hC10_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [tgt10]
      have hden : 2 * C10 * ((J : ℝ) ^ 2 + 1) ≠ 0 := by positivity
      have hle : (J : ℝ) ^ 2 ≤ (J : ℝ) ^ 2 + 1 := by linarith
      have h1 : C10 * ((J : ℝ) ^ 2 * (2 * (L₀ / (2 * C10 * ((J : ℝ) ^ 2 + 1))))) =
          (J : ℝ) ^ 2 / ((J : ℝ) ^ 2 + 1) * L₀ := by field_simp [hden]
      rw [h1]
      have h2 : (J : ℝ) ^ 2 / ((J : ℝ) ^ 2 + 1) ≤ 1 := (div_le_one (by positivity)).mpr hle
      nlinarith [hL₀]
    refine (add_le_add hsum_d hsum_c).trans ?_
    rw [← ENNReal.ofReal_add hL₀.le hL₀.le, two_mul]
  obtain ⟨N_L10, hN_L10⟩ := hN_L10_ex
  -- Part 4: Residual gradient L^{10/7} error ≤ ε
  have hN_err_ex : ∃ N, ∀ n ≥ N,
      ∑ k : Fin 3, ∫⁻ q : ℝ × R3, ENNReal.ofReal (‖fderiv ℝ (fun z : R3 =>
        (∑ j : Fin J, ((‖vn j n q.1 z‖ ^ 4 : ℝ) : ℂ) * vn j n q.1 z) -
        ((‖∑ j : Fin J, vn j n q.1 z‖ ^ 4 : ℝ) : ℂ) * (∑ j : Fin J, vn j n q.1 z)) q.2 (single k 1)‖ ^ (10 / 7 : ℝ)) ∂μST ≤
      ENNReal.ofReal ε := by
    set K_out : ℝ := (160 * ((J : ℝ) ^ 3 + 1)) ^ (10 / 7 : ℝ) * ((2 * (J : ℝ) ^ 2 + 1) ^ (3 / 7 : ℝ))
    have hKout_pos : 0 < K_out := by positivity
    set tgt_e : ℝ := ε / (6 * K_out * ((J : ℝ) ^ 2 + 1))
    have htgte_pos : 0 < tgt_e := by positivity
    -- Term A: (‖∂_k vn j n‖ * ‖vn j n‖^3 * ‖vn i n‖)^(10/7) → 0
    have hpairA : ∀ p : (Fin J × Fin J) × Fin 3, ∃ N, ∀ n ≥ N, p.1.1 ≠ p.1.2 →
        ∫⁻ q : ℝ × R3, ENNReal.ofReal ((‖fderiv ℝ (vn p.1.1 n q.1) q.2 (single p.2 1)‖ * ‖vn p.1.1 n q.1 q.2‖ ^ 3 * ‖vn p.1.2 n q.1 q.2‖) ^ (10 / 7 : ℝ)) ∂μST ≤
          ENNReal.ofReal tgt_e := by
      intro ⟨⟨j, i⟩, k⟩
      by_cases hij : j = i
      · exact ⟨0, fun _ _ hne => absurd hij hne⟩
      have hpq : ((7 / 6 : ℝ)).HolderConjugate 7 := by rw [Real.holderConjugate_iff]; norm_num
      let FA : ℝ × R3 → ℝ := fun q => (‖fderiv ℝ (v j q.1) q.2 (single k 1)‖ * ‖v j q.1 q.2‖ ^ 3) ^ (10 / 7 : ℝ)
      let GA : ℝ × R3 → ℝ := fun q => ‖v i q.1 q.2‖ ^ (10 / 7 : ℝ)
      have hFA_le : ∫⁻ q : ℝ × R3, ENNReal.ofReal (FA q ^ (7 / 6 : ℝ)) ∂μST ≤ ENNReal.ofReal (Mg j + L₀) := by
        have hpt : ∀ q : ℝ × R3, ENNReal.ofReal (FA q ^ (7 / 6 : ℝ)) ≤
            ENNReal.ofReal (‖fderiv ℝ (v j q.1) q.2 (single k 1)‖ ^ (10 / 3 : ℝ)) + ENNReal.ofReal (‖v j q.1 q.2‖ ^ 10) := fun q => by
          dsimp only [FA]
          rw [← Real.rpow_mul (by positivity)]
          have h106 : (10 / 7 : ℝ) * (7 / 6 : ℝ) = 5 / 3 := by norm_num
          rw [h106, Real.mul_rpow (norm_nonneg _) (by positivity), ← Real.rpow_natCast ‖v j q.1 q.2‖ 3,
            ← Real.rpow_mul (norm_nonneg _)]
          norm_num
          have hy := Real.young_inequality_of_nonneg (Real.rpow_nonneg (norm_nonneg (fderiv ℝ (v j q.1) q.2 (single k 1))) (5 / 3 : ℝ))
            (Real.rpow_nonneg (norm_nonneg (v j q.1 q.2)) (5 : ℝ)) (show (2 : ℝ).HolderConjugate 2 by rw [Real.holderConjugate_iff]; norm_num)
          rw [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)] at hy
          norm_num at hy
          have hle : ‖fderiv ℝ (v j q.1) q.2 (single k 1)‖ ^ (5 / 3 : ℝ) * ‖v j q.1 q.2‖ ^ 5 ≤
              ‖fderiv ℝ (v j q.1) q.2 (single k 1)‖ ^ (10 / 3 : ℝ) + ‖v j q.1 q.2‖ ^ 10 := by
            linarith only [hy, show (0 : ℝ) ≤ ‖fderiv ℝ (v j q.1) q.2 (single k 1)‖ ^ (10 / 3 : ℝ) by positivity,
              pow_nonneg (norm_nonneg (v j q.1 q.2)) 10]
          rw [show ‖v j q.1 q.2‖ₑ ^ 10 = ENNReal.ofReal (‖v j q.1 q.2‖ ^ 10) by rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 10],
            ← ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) 10)]
          exact ENNReal.ofReal_le_ofReal hle
        refine (lintegral_mono hpt).trans ?_
        rw [lintegral_add_left (((hdv_cont j k).norm.measurable.pow_const (10 / 3 : ℝ)).ennreal_ofReal)]
        refine (add_le_add (hMg_k j k) (hv_L10_j j)).trans ?_
        rw [← ENNReal.ofReal_add (hMg_nn j) hL₀.le]
      have hGA_le : ∫⁻ q : ℝ × R3, ENNReal.ofReal (GA q ^ (7 : ℝ)) ∂μST ≤ ENNReal.ofReal L₀ := by
        have hpt : ∀ q : ℝ × R3, GA q ^ (7 : ℝ) = ‖v i q.1 q.2‖ ^ 10 := fun q => by
          dsimp only [GA]; rw [← Real.rpow_mul (norm_nonneg _)]; norm_num
        simp_rw [hpt]; exact hv_L10_j i
      have hlim := spacetime_orth_prod_tendsto_zero FA GA
        (((hdv_cont j k).norm.mul ((hv_cont j).norm.pow 3)).rpow_const (fun _ => Or.inr (by norm_num)))
        ((hv_cont i).norm.rpow_const (fun _ => Or.inr (by norm_num)))
        (fun _ => by positivity) (fun _ => by positivity)
        hpq (add_nonneg (hMg_nn j) hL₀.le) hL₀.le hFA_le hGA_le (la j) (la i) (τ j) (τ i) t₀ (x j) (x i)
        (fun n => (hψ j n).1) (fun n => (hψ i n).1) (horth j i hij)
      rw [Metric.tendsto_atTop] at hlim
      obtain ⟨N, hN⟩ := hlim tgt_e htgte_pos
      refine ⟨N, fun n hn _ => ?_⟩
      have h1 := hN n hn
      have hli_p := (hψ i n).1; have hlj_p := (hψ j n).1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => by positivity)] at h1
      have hcongr : ∀ q : ℝ × R3,
          (‖fderiv ℝ (vn j n q.1) q.2 (single k 1)‖ * ‖vn j n q.1 q.2‖ ^ 3 * ‖vn i n q.1 q.2‖) ^ (10 / 7 : ℝ) =
          (la j n ^ (5 / (7 / 6 : ℝ)) * FA (la j n ^ 2 * (q.1 - t₀ n - τ j n), la j n • (q.2 - x j n))) *
          (la i n ^ (5 / (7 : ℝ)) * GA (la i n ^ 2 * (q.1 - t₀ n - τ i n), la i n • (q.2 - x i n))) := fun q => by
        dsimp only [FA, GA]
        rw [hdvn_eq j n q k, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (Real.sqrt_pos.mpr (hψ j n).1), abs_of_pos (hψ j n).1]
        have hvnj : ‖vn j n q.1 q.2‖ = Real.sqrt (la j n) * ‖v j (la j n ^ 2 * (q.1 - t₀ n - τ j n)) (la j n • (q.2 - x j n))‖ := by
          dsimp only [vn]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr (hψ j n).1)]
        have hvni : ‖vn i n q.1 q.2‖ = Real.sqrt (la i n) * ‖v i (la i n ^ 2 * (q.1 - t₀ n - τ i n)) (la i n • (q.2 - x i n))‖ := by
          dsimp only [vn]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr (hψ i n).1)]
        have hlj_p := (hψ j n).1; have hli_p := (hψ i n).1
        rw [hvnj, hvni, mul_pow, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (norm_nonneg _)]
        have hlj : (Real.sqrt (la j n) * la j n * Real.sqrt (la j n) ^ 3) ^ (10 / 7 : ℝ) = la j n ^ (5 / (7 / 6 : ℝ)) := by
          have h3 : Real.sqrt (la j n) * la j n * Real.sqrt (la j n) ^ 3 = la j n ^ 3 := by
            have hsq := Real.sq_sqrt (hψ j n).1.le
            calc Real.sqrt (la j n) * la j n * Real.sqrt (la j n) ^ 3 = (Real.sqrt (la j n) ^ 2) ^ 2 * la j n := by ring
              _ = la j n ^ 2 * la j n := by rw [hsq]
              _ = la j n ^ 3 := by ring
          rw [h3, ← Real.rpow_natCast (la j n) 3, ← Real.rpow_mul (hψ j n).1.le]; norm_num
        have hli : Real.sqrt (la i n) ^ (10 / 7 : ℝ) = la i n ^ (5 / (7 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hψ i n).1.le]; norm_num
        have hrearr : Real.sqrt (la j n) * la j n * ‖fderiv ℝ (v j (la j n ^ 2 * (q.1 - t₀ n - τ j n))) (la j n • (q.2 - x j n)) (single k 1)‖ *
            (Real.sqrt (la j n) ^ 3 * ‖v j (la j n ^ 2 * (q.1 - t₀ n - τ j n)) (la j n • (q.2 - x j n))‖ ^ 3) =
            (Real.sqrt (la j n) * la j n * Real.sqrt (la j n) ^ 3) *
            (‖fderiv ℝ (v j (la j n ^ 2 * (q.1 - t₀ n - τ j n))) (la j n • (q.2 - x j n)) (single k 1)‖ *
              ‖v j (la j n ^ 2 * (q.1 - t₀ n - τ j n)) (la j n • (q.2 - x j n))‖ ^ 3) := by ring
        rw [hrearr, Real.mul_rpow (by positivity) (by positivity), hlj, hli]
      have hpr_int : Integrable (fun q : ℝ × R3 =>
          (‖fderiv ℝ (vn j n q.1) q.2 (single k 1)‖ * ‖vn j n q.1 q.2‖ ^ 3 * ‖vn i n q.1 q.2‖) ^ (10 / 7 : ℝ)) μST := by
        refine (((hdvn_103_int j n k).add (hvn_10_int j n)).add (hvn_10_int i n)).mono'
          ((((hdvn_c j n k).norm.mul ((hvn_c j n).norm.pow 3)).mul (hvn_c i n).norm).rpow_const (fun _ => Or.inr (by norm_num))).aestronglyMeasurable
          (of_forall fun q => by
            rw [Real.norm_of_nonneg (by positivity)]
            rw [Real.mul_rpow (by positivity) (norm_nonneg _)]
            have hbase_nn : 0 ≤ ‖fderiv ℝ (vn j n q.1) q.2 (single k 1)‖ * ‖vn j n q.1 q.2‖ ^ 3 := by positivity
            have hy := Real.young_inequality_of_nonneg (Real.rpow_nonneg hbase_nn (10 / 7 : ℝ))
              (Real.rpow_nonneg (norm_nonneg (vn i n q.1 q.2)) (10 / 7 : ℝ)) hpq
            rw [← Real.rpow_mul hbase_nn, ← Real.rpow_mul (norm_nonneg _)] at hy
            have h106 : (10 / 7 : ℝ) * (7 / 6 : ℝ) = 5 / 3 := by norm_num
            have h107 : (10 / 7 : ℝ) * (7 : ℝ) = 10 := by norm_num
            have h53 : (‖fderiv ℝ (vn j n q.1) q.2 (single k 1)‖ * ‖vn j n q.1 q.2‖ ^ 3) ^ (5 / 3 : ℝ) =
                ‖fderiv ℝ (vn j n q.1) q.2 (single k 1)‖ ^ (5 / 3 : ℝ) * ‖vn j n q.1 q.2‖ ^ 5 := by
              rw [Real.mul_rpow (norm_nonneg _) (by positivity), ← Real.rpow_natCast ‖vn j n q.1 q.2‖ 3,
                ← Real.rpow_mul (norm_nonneg _)]; norm_num
            rw [h106, h107, Real.rpow_ofNat, h53] at hy
            have hy2 := Real.young_inequality_of_nonneg (Real.rpow_nonneg (norm_nonneg (fderiv ℝ (vn j n q.1) q.2 (single k 1))) (5 / 3 : ℝ))
              (Real.rpow_nonneg (norm_nonneg (vn j n q.1 q.2)) (5 : ℝ)) (show (2 : ℝ).HolderConjugate 2 by rw [Real.holderConjugate_iff]; norm_num)
            rw [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)] at hy2
            norm_num at hy2
            simp only [Pi.add_apply]
            linarith only [hy, hy2, show (0 : ℝ) ≤ ‖fderiv ℝ (vn j n q.1) q.2 (single k 1)‖ ^ (10 / 3 : ℝ) by positivity,
              pow_nonneg (norm_nonneg (vn j n q.1 q.2)) 10, pow_nonneg (norm_nonneg (vn i n q.1 q.2)) 10])
      rw [← ofReal_integral_eq_lintegral_ofReal hpr_int (of_forall fun _ => by positivity)]
      simp_rw [hcongr]
      exact ENNReal.ofReal_le_ofReal h1.le
    -- Term B: (‖∂_k vn j n‖ * ‖vn i n‖^4)^(10/7) → 0
    have hpairB : ∀ p : (Fin J × Fin J) × Fin 3, ∃ N, ∀ n ≥ N, p.1.1 ≠ p.1.2 →
        ∫⁻ q : ℝ × R3, ENNReal.ofReal ((‖fderiv ℝ (vn p.1.1 n q.1) q.2 (single p.2 1)‖ * ‖vn p.1.2 n q.1 q.2‖ ^ 4) ^ (10 / 7 : ℝ)) ∂μST ≤
          ENNReal.ofReal tgt_e := by
      intro ⟨⟨j, i⟩, k⟩
      by_cases hij : j = i
      · exact ⟨0, fun _ _ hne => absurd hij hne⟩
      have hpq : ((7 / 3 : ℝ)).HolderConjugate (7 / 4 : ℝ) := by rw [Real.holderConjugate_iff]; norm_num
      let FB : ℝ × R3 → ℝ := fun q => ‖fderiv ℝ (v j q.1) q.2 (single k 1)‖ ^ (10 / 7 : ℝ)
      let GB : ℝ × R3 → ℝ := fun q => (‖v i q.1 q.2‖ ^ 4) ^ (10 / 7 : ℝ)
      have hFB_le : ∫⁻ q : ℝ × R3, ENNReal.ofReal (FB q ^ (7 / 3 : ℝ)) ∂μST ≤ ENNReal.ofReal (Mg j) := by
        have hpt : ∀ q : ℝ × R3, FB q ^ (7 / 3 : ℝ) = ‖fderiv ℝ (v j q.1) q.2 (single k 1)‖ ^ (10 / 3 : ℝ) := fun q => by
          dsimp only [FB]; rw [← Real.rpow_mul (norm_nonneg _)]; norm_num
        simp_rw [hpt]; exact hMg_k j k
      have hGB_le : ∫⁻ q : ℝ × R3, ENNReal.ofReal (GB q ^ (7 / 4 : ℝ)) ∂μST ≤ ENNReal.ofReal L₀ := by
        have hpt : ∀ q : ℝ × R3, GB q ^ (7 / 4 : ℝ) = ‖v i q.1 q.2‖ ^ 10 := fun q => by
          dsimp only [GB]; rw [← Real.rpow_mul (by positivity), ← Real.rpow_natCast ‖v i q.1 q.2‖ 4,
            ← Real.rpow_mul (norm_nonneg _)]; norm_num
        simp_rw [hpt]; exact hv_L10_j i
      have hlim := spacetime_orth_prod_tendsto_zero FB GB
        ((hdv_cont j k).norm.rpow_const (fun _ => Or.inr (by norm_num)))
        (((hv_cont i).norm.pow 4).rpow_const (fun _ => Or.inr (by norm_num)))
        (fun _ => by positivity) (fun _ => by positivity)
        hpq (hMg_nn j) hL₀.le hFB_le hGB_le (la j) (la i) (τ j) (τ i) t₀ (x j) (x i)
        (fun n => (hψ j n).1) (fun n => (hψ i n).1) (horth j i hij)
      rw [Metric.tendsto_atTop] at hlim
      obtain ⟨N, hN⟩ := hlim tgt_e htgte_pos
      refine ⟨N, fun n hn _ => ?_⟩
      have h1 := hN n hn
      have hli_p := (hψ i n).1; have hlj_p := (hψ j n).1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => by positivity)] at h1
      have hcongr : ∀ q : ℝ × R3,
          (‖fderiv ℝ (vn j n q.1) q.2 (single k 1)‖ * ‖vn i n q.1 q.2‖ ^ 4) ^ (10 / 7 : ℝ) =
          (la j n ^ (5 / (7 / 3 : ℝ)) * FB (la j n ^ 2 * (q.1 - t₀ n - τ j n), la j n • (q.2 - x j n))) *
          (la i n ^ (5 / (7 / 4 : ℝ)) * GB (la i n ^ 2 * (q.1 - t₀ n - τ i n), la i n • (q.2 - x i n))) := fun q => by
        dsimp only [FB, GB]
        rw [hdvn_eq j n q k, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (Real.sqrt_pos.mpr (hψ j n).1), abs_of_pos (hψ j n).1]
        have hvni : ‖vn i n q.1 q.2‖ = Real.sqrt (la i n) * ‖v i (la i n ^ 2 * (q.1 - t₀ n - τ i n)) (la i n • (q.2 - x i n))‖ := by
          dsimp only [vn]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr (hψ i n).1)]
        have hlj_p := (hψ j n).1; have hli_p := (hψ i n).1
        have hlj : (Real.sqrt (la j n) * la j n) ^ (10 / 7 : ℝ) = la j n ^ (5 / (7 / 3 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one (hψ j n).1.ne', ← Real.rpow_mul (hψ j n).1.le]; norm_num
        have hli : (Real.sqrt (la i n) ^ 4) ^ (10 / 7 : ℝ) = la i n ^ (5 / (7 / 4 : ℝ)) := by
          have hsq : Real.sqrt (la i n) ^ 4 = la i n ^ 2 := by
            calc Real.sqrt (la i n) ^ 4 = (Real.sqrt (la i n) ^ 2) ^ 2 := by ring
              _ = la i n ^ 2 := by rw [Real.sq_sqrt (hψ i n).1.le]
          rw [hsq, ← Real.rpow_natCast (la i n) 2, ← Real.rpow_mul (hψ i n).1.le]; norm_num
        rw [hvni, mul_pow, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (norm_nonneg _), hlj,
          Real.mul_rpow (by positivity) (by positivity), hli]
      have hpr_int : Integrable (fun q : ℝ × R3 =>
          (‖fderiv ℝ (vn j n q.1) q.2 (single k 1)‖ * ‖vn i n q.1 q.2‖ ^ 4) ^ (10 / 7 : ℝ)) μST := by
        refine ((hdvn_103_int j n k).add (hvn_10_int i n)).mono'
          (((hdvn_c j n k).norm.mul ((hvn_c i n).norm.pow 4)).rpow_const (fun _ => Or.inr (by norm_num))).aestronglyMeasurable
          (of_forall fun q => by
            rw [Real.norm_of_nonneg (by positivity), Real.mul_rpow (norm_nonneg _) (by positivity)]
            have hy := Real.young_inequality_of_nonneg (Real.rpow_nonneg (norm_nonneg (fderiv ℝ (vn j n q.1) q.2 (single k 1))) (10 / 7 : ℝ))
              (Real.rpow_nonneg (pow_nonneg (norm_nonneg (vn i n q.1 q.2)) 4) (10 / 7 : ℝ)) hpq
            rw [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (by positivity)] at hy
            have h452 : (‖vn i n q.1 q.2‖ ^ 4) ^ ((10 / 7 : ℝ) * (7 / 4 : ℝ)) = ‖vn i n q.1 q.2‖ ^ 10 := by
              rw [← Real.rpow_natCast ‖vn i n q.1 q.2‖ 4, ← Real.rpow_mul (norm_nonneg _)]; norm_num
            rw [h452, show (10 / 7 : ℝ) * (7 / 3 : ℝ) = 10 / 3 by norm_num] at hy
            simp only [Pi.add_apply]
            linarith only [hy, show (0 : ℝ) ≤ ‖fderiv ℝ (vn j n q.1) q.2 (single k 1)‖ ^ (10 / 3 : ℝ) by positivity,
              pow_nonneg (norm_nonneg (vn i n q.1 q.2)) 10])
      rw [← ofReal_integral_eq_lintegral_ofReal hpr_int (of_forall fun _ => by positivity)]
      simp_rw [hcongr]
      exact ENNReal.ofReal_le_ofReal h1.le
    choose NA hNA using hpairA
    choose NB hNB using hpairB
    refine ⟨max (Finset.univ.sup NA) (Finset.univ.sup NB), fun n hn => ?_⟩
    have hnA : Finset.univ.sup NA ≤ n := le_trans (le_max_left _ _) hn
    have hnB : Finset.univ.sup NB ≤ n := le_trans (le_max_right _ _) hn
    have hk_le : ∀ k : Fin 3,
        ∫⁻ q : ℝ × R3, ENNReal.ofReal (‖fderiv ℝ (fun z : R3 =>
          (∑ j : Fin J, ((‖vn j n q.1 z‖ ^ 4 : ℝ) : ℂ) * vn j n q.1 z) -
          ((‖∑ j : Fin J, vn j n q.1 z‖ ^ 4 : ℝ) : ℂ) * (∑ j : Fin J, vn j n q.1 z)) q.2 (single k 1)‖ ^ (10 / 7 : ℝ)) ∂μST ≤
        ENNReal.ofReal (ε / 3) := fun k => by
      have hpt : ∀ q : ℝ × R3,
          ENNReal.ofReal (‖fderiv ℝ (fun z : R3 =>
            (∑ j : Fin J, ((‖vn j n q.1 z‖ ^ 4 : ℝ) : ℂ) * vn j n q.1 z) -
            ((‖∑ j : Fin J, vn j n q.1 z‖ ^ 4 : ℝ) : ℂ) * (∑ j : Fin J, vn j n q.1 z)) q.2 (single k 1)‖ ^ (10 / 7 : ℝ)) ≤
          ENNReal.ofReal K_out * ∑ j : Fin J, ∑ i ∈ Finset.univ.erase j,
            (ENNReal.ofReal ((‖fderiv ℝ (vn j n q.1) q.2 (single k 1)‖ * ‖vn j n q.1 q.2‖ ^ 3 * ‖vn i n q.1 q.2‖) ^ (10 / 7 : ℝ)) +
             ENNReal.ofReal ((‖fderiv ℝ (vn j n q.1) q.2 (single k 1)‖ * ‖vn i n q.1 q.2‖ ^ 4) ^ (10 / 7 : ℝ))) := fun q => by
        have hdiff_j : ∀ j : Fin J, Differentiable ℝ (vn j n q.1) := fun j =>
          ((hvn_cd j n).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
        have hb := sum_quintic_fderiv_bound (fun j => vn j n q.1) hdiff_j q.2 k
        have hb_rpow := Real.rpow_le_rpow (norm_nonneg _) hb (by norm_num : (0 : ℝ) ≤ 10 / 7)
        rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)] at hb_rpow
        -- Apply finset_sum_rpow_le to the double sum (at most J^2 terms, each a sum of 2 terms -> factor (2 J^2)^(3/7))
        have hsum_rpow : (∑ j : Fin J, ∑ i ∈ Finset.univ.erase j,
            (‖fderiv ℝ (vn j n q.1) q.2 (single k 1)‖ * ‖vn j n q.1 q.2‖ ^ 3 * ‖vn i n q.1 q.2‖ +
             ‖fderiv ℝ (vn j n q.1) q.2 (single k 1)‖ * ‖vn i n q.1 q.2‖ ^ 4)) ^ (10 / 7 : ℝ) ≤
            (2 * (J : ℝ) ^ 2 + 1) ^ (3 / 7 : ℝ) * ∑ j : Fin J, ∑ i ∈ Finset.univ.erase j,
              ((‖fderiv ℝ (vn j n q.1) q.2 (single k 1)‖ * ‖vn j n q.1 q.2‖ ^ 3 * ‖vn i n q.1 q.2‖) ^ (10 / 7 : ℝ) +
               (‖fderiv ℝ (vn j n q.1) q.2 (single k 1)‖ * ‖vn i n q.1 q.2‖ ^ 4) ^ (10 / 7 : ℝ)) := by
          have h1 := finset_sum_rpow_le Finset.univ
            (f := fun j => ∑ i ∈ Finset.univ.erase j,
              (‖fderiv ℝ (vn j n q.1) q.2 (single k 1)‖ * ‖vn j n q.1 q.2‖ ^ 3 * ‖vn i n q.1 q.2‖ +
               ‖fderiv ℝ (vn j n q.1) q.2 (single k 1)‖ * ‖vn i n q.1 q.2‖ ^ 4))
            (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (p := (10 / 7 : ℝ)) (by norm_num)
          have h2 : ∀ j : Fin J,
              (∑ i ∈ Finset.univ.erase j,
                (‖fderiv ℝ (vn j n q.1) q.2 (single k 1)‖ * ‖vn j n q.1 q.2‖ ^ 3 * ‖vn i n q.1 q.2‖ +
                 ‖fderiv ℝ (vn j n q.1) q.2 (single k 1)‖ * ‖vn i n q.1 q.2‖ ^ 4)) ^ (10 / 7 : ℝ) ≤
              (J : ℝ) ^ (3 / 7 : ℝ) * 2 ^ (3 / 7 : ℝ) * ∑ i ∈ Finset.univ.erase j,
                ((‖fderiv ℝ (vn j n q.1) q.2 (single k 1)‖ * ‖vn j n q.1 q.2‖ ^ 3 * ‖vn i n q.1 q.2‖) ^ (10 / 7 : ℝ) +
                 (‖fderiv ℝ (vn j n q.1) q.2 (single k 1)‖ * ‖vn i n q.1 q.2‖ ^ 4) ^ (10 / 7 : ℝ)) := fun j => by
            have ha := finset_sum_rpow_le (Finset.univ.erase j)
              (f := fun i => ‖fderiv ℝ (vn j n q.1) q.2 (single k 1)‖ * ‖vn j n q.1 q.2‖ ^ 3 * ‖vn i n q.1 q.2‖ +
                ‖fderiv ℝ (vn j n q.1) q.2 (single k 1)‖ * ‖vn i n q.1 q.2‖ ^ 4)
              (fun _ _ => by positivity) (p := (10 / 7 : ℝ)) (by norm_num)
            have hcard : ((Finset.univ.erase j).card : ℝ) ^ ((10 / 7 : ℝ) - 1) ≤ (J : ℝ) ^ (3 / 7 : ℝ) := by
              rw [show (10 / 7 : ℝ) - 1 = 3 / 7 by norm_num]
              refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by norm_num)
              have : (Finset.univ.erase j).card ≤ J := by
                calc (Finset.univ.erase j).card ≤ (Finset.univ : Finset (Fin J)).card := Finset.card_le_card (Finset.erase_subset _ _)
                  _ = J := Fintype.card_fin J
              exact_mod_cast this
            have htwo : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a + b) ^ (10 / 7 : ℝ) ≤ 2 ^ (3 / 7 : ℝ) * (a ^ (10 / 7 : ℝ) + b ^ (10 / 7 : ℝ)) := fun a b ha hb => by
              have h := finset_sum_rpow_le (Finset.univ : Finset (Fin 2)) (f := ![a, b])
                (fun idx _ => by fin_cases idx <;> simpa using ‹_›) (p := (10 / 7 : ℝ)) (by norm_num)
              simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, Matrix.cons_val_zero,
                Matrix.cons_val_one, Matrix.head_cons, show (10 / 7 : ℝ) - 1 = 3 / 7 by norm_num] at h
              exact h
            have hsum2 : ∑ i ∈ Finset.univ.erase j,
                (‖fderiv ℝ (vn j n q.1) q.2 (single k 1)‖ * ‖vn j n q.1 q.2‖ ^ 3 * ‖vn i n q.1 q.2‖ +
                 ‖fderiv ℝ (vn j n q.1) q.2 (single k 1)‖ * ‖vn i n q.1 q.2‖ ^ 4) ^ (10 / 7 : ℝ) ≤
                2 ^ (3 / 7 : ℝ) * ∑ i ∈ Finset.univ.erase j,
                  ((‖fderiv ℝ (vn j n q.1) q.2 (single k 1)‖ * ‖vn j n q.1 q.2‖ ^ 3 * ‖vn i n q.1 q.2‖) ^ (10 / 7 : ℝ) +
                   (‖fderiv ℝ (vn j n q.1) q.2 (single k 1)‖ * ‖vn i n q.1 q.2‖ ^ 4) ^ (10 / 7 : ℝ)) := by
              rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => htwo _ _ (by positivity) (by positivity)
            calc _ ≤ ((Finset.univ.erase j).card : ℝ) ^ ((10 / 7 : ℝ) - 1) * _ := ha
              _ ≤ (J : ℝ) ^ (3 / 7 : ℝ) * _ := mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ => by positivity)
              _ ≤ (J : ℝ) ^ (3 / 7 : ℝ) * (2 ^ (3 / 7 : ℝ) * _) := mul_le_mul_of_nonneg_left hsum2 (by positivity)
              _ = _ := by ring
          have h3 : (J : ℝ) ^ ((10 / 7 : ℝ) - 1) * ((J : ℝ) ^ (3 / 7 : ℝ) * 2 ^ (3 / 7 : ℝ)) ≤ (2 * (J : ℝ) ^ 2 + 1) ^ (3 / 7 : ℝ) := by
            rw [show (10 / 7 : ℝ) - 1 = 3 / 7 by norm_num, ← Real.mul_rpow (by positivity) (by positivity),
              ← Real.mul_rpow (by positivity) (by positivity)]
            refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
            have : (J : ℝ) * ((J : ℝ) * 2) = 2 * (J : ℝ) ^ 2 := by ring
            linarith
          simp only [Finset.card_univ, Fintype.card_fin] at h1
          have h4 := h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => h2 j) (by positivity))
          rw [← Finset.mul_sum, ← mul_assoc] at h4
          exact h4.trans (mul_le_mul_of_nonneg_right h3 (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity))
        have htot := hb_rpow.trans (mul_le_mul_of_nonneg_left hsum_rpow (by positivity))
        rw [← mul_assoc] at htot
        refine (ENNReal.ofReal_le_ofReal htot).trans ?_
        rw [ENNReal.ofReal_mul hKout_pos.le,
          ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) zero_le
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
        exact Finset.sum_le_sum fun i _ => by rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      refine (lintegral_mono hpt).trans ?_
      have hm_ij : ∀ (j i : Fin J), Measurable (fun q : ℝ × R3 =>
          ENNReal.ofReal ((‖fderiv ℝ (vn j n q.1) q.2 (single k 1)‖ * ‖vn j n q.1 q.2‖ ^ 3 * ‖vn i n q.1 q.2‖) ^ (10 / 7 : ℝ)) +
          ENNReal.ofReal ((‖fderiv ℝ (vn j n q.1) q.2 (single k 1)‖ * ‖vn i n q.1 q.2‖ ^ 4) ^ (10 / 7 : ℝ))) := fun j i =>
        ((((hdvn_c j n k).norm.measurable.mul ((hvn_c j n).norm.measurable.pow_const 3) |>.mul (hvn_c i n).norm.measurable).pow_const (10 / 7 : ℝ)).ennreal_ofReal.add
          (((hdvn_c j n k).norm.measurable.mul ((hvn_c i n).norm.measurable.pow_const 4)).pow_const (10 / 7 : ℝ)).ennreal_ofReal)
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_finset_sum _ (fun j _ => Finset.measurable_sum _ fun i _ => hm_ij j i)]
      have hinner_j : ∀ j : Fin J, ∫⁻ q : ℝ × R3, ∑ i ∈ Finset.univ.erase j,
          (ENNReal.ofReal ((‖fderiv ℝ (vn j n q.1) q.2 (single k 1)‖ * ‖vn j n q.1 q.2‖ ^ 3 * ‖vn i n q.1 q.2‖) ^ (10 / 7 : ℝ)) +
           ENNReal.ofReal ((‖fderiv ℝ (vn j n q.1) q.2 (single k 1)‖ * ‖vn i n q.1 q.2‖ ^ 4) ^ (10 / 7 : ℝ))) ∂μST ≤
          ENNReal.ofReal ((J : ℝ) * (2 * tgt_e)) := fun j => by
        rw [lintegral_finset_sum _ (fun i _ => hm_ij j i)]
        have h1 : ∑ i ∈ Finset.univ.erase j, ∫⁻ q : ℝ × R3,
            (ENNReal.ofReal ((‖fderiv ℝ (vn j n q.1) q.2 (single k 1)‖ * ‖vn j n q.1 q.2‖ ^ 3 * ‖vn i n q.1 q.2‖) ^ (10 / 7 : ℝ)) +
             ENNReal.ofReal ((‖fderiv ℝ (vn j n q.1) q.2 (single k 1)‖ * ‖vn i n q.1 q.2‖ ^ 4) ^ (10 / 7 : ℝ))) ∂μST ≤
            ∑ _i ∈ Finset.univ.erase j, ENNReal.ofReal (2 * tgt_e) := Finset.sum_le_sum fun i hi => by
          have hne : j ≠ i := (Finset.mem_erase.mp hi).1.symm
          rw [lintegral_add_left ((show Measurable (fun q : ℝ × R3 => (‖fderiv ℝ (vn j n q.1) q.2 (single k 1)‖ * ‖vn j n q.1 q.2‖ ^ 3 * ‖vn i n q.1 q.2‖) ^ (10 / 7 : ℝ)) from (((hdvn_c j n k).norm.measurable.mul ((hvn_c j n).norm.measurable.pow_const 3)).mul (hvn_c i n).norm.measurable).pow_const (10 / 7 : ℝ)).ennreal_ofReal)]
          have ha := hNA ((j, i), k) n (le_trans (Finset.le_sup (Finset.mem_univ ((j, i), k))) hnA) hne
          have hb := hNB ((j, i), k) n (le_trans (Finset.le_sup (Finset.mem_univ ((j, i), k))) hnB) hne
          refine (add_le_add ha hb).trans ?_
          rw [← ENNReal.ofReal_add htgte_pos.le htgte_pos.le, two_mul]
        refine h1.trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
        have hcard : (Finset.univ.erase j).card ≤ J := by
          calc (Finset.univ.erase j).card ≤ (Finset.univ : Finset (Fin J)).card := Finset.card_le_card (Finset.erase_subset _ _)
            _ = J := Fintype.card_fin J
        exact_mod_cast hcard
      have htot_e : ∑ j : Fin J, ∫⁻ q : ℝ × R3, ∑ i ∈ Finset.univ.erase j,
          (ENNReal.ofReal ((‖fderiv ℝ (vn j n q.1) q.2 (single k 1)‖ * ‖vn j n q.1 q.2‖ ^ 3 * ‖vn i n q.1 q.2‖) ^ (10 / 7 : ℝ)) +
           ENNReal.ofReal ((‖fderiv ℝ (vn j n q.1) q.2 (single k 1)‖ * ‖vn i n q.1 q.2‖ ^ 4) ^ (10 / 7 : ℝ))) ∂μST ≤
          ENNReal.ofReal ((J : ℝ) ^ 2 * (2 * tgt_e)) := by
        refine (Finset.sum_le_sum fun j _ => hinner_j j).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
      refine (mul_le_mul_of_nonneg_left htot_e zero_le).trans ?_
      rw [← ENNReal.ofReal_mul hKout_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [tgt_e]
      have hden : 6 * K_out * ((J : ℝ) ^ 2 + 1) ≠ 0 := by positivity
      have h1 : K_out * ((J : ℝ) ^ 2 * (2 * (ε / (6 * K_out * ((J : ℝ) ^ 2 + 1))))) =
          (J : ℝ) ^ 2 / ((J : ℝ) ^ 2 + 1) * (ε / 3) := by field_simp [hden]; ring
      rw [h1]
      have h2 : (J : ℝ) ^ 2 / ((J : ℝ) ^ 2 + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      nlinarith [hε]
    refine (Finset.sum_le_sum fun k _ => hk_le k).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num; linarith)
  obtain ⟨N_err, hN_err⟩ := hN_err_ex
  -- Combine all 4 thresholds!
  refine ⟨max N_init (max N_E (max N_L10 N_err)), fun n hn => ?_⟩
  have hn_init : N_init ≤ n := le_trans (le_max_left _ _) hn
  have hn_E : N_E ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_L10 : N_L10 ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hn_err : N_err ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  let u0 : ℝ → R3 → ℂ := fun t y => ∑ j : Fin J, vn j n t y
  let g₀ : SchwartzMap R3 ℂ := ∑ j : Fin J, vn_sch j n (t₀ n)
  -- C0H1 for u0
  have hu0_c0 : ∃ w : C(ℝ, R3 →₂[volume] R3 →L[ℝ] ℂ), ∀ t, ∀ᵐ y, fderiv ℝ (u0 t) y = w t y := by
    have hper : ∀ j : Fin J, ∃ W : C(ℝ, R3 →₂[volume] R3 →L[ℝ] ℂ), ∀ t, ∀ᵐ y, fderiv ℝ (vn j n t) y = W t y := fun j =>
      c0h1_rescale_translate (hv j).1.1 (hv j).1.2.2 (hψ j n).1 (t₀ n) (τ j n) (x j n)
    choose W hW using hper
    refine ⟨⟨fun t => ∑ j : Fin J, W j t, continuous_finset_sum Finset.univ fun j _ => (W j).continuous⟩, fun t => ?_⟩
    have hfd_sum : ∀ y : R3, fderiv ℝ (u0 t) y = ∑ j : Fin J, fderiv ℝ (vn j n t) y := fun y => by
      have h : HasFDerivAt (fun z : R3 => ∑ j : Fin J, vn j n t z) (∑ j : Fin J, fderiv ℝ (vn j n t) y) y :=
        HasFDerivAt.fun_sum fun j _ => (((hvn_cd j n).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) y).hasFDerivAt
      exact h.fderiv
    have hcoe_sum : ∀ᵐ y : R3 ∂volume, ((∑ j : Fin J, W j t : R3 →₂[volume] R3 →L[ℝ] ℂ) : R3 → R3 →L[ℝ] ℂ) y =
        ∑ j : Fin J, (W j t : R3 → R3 →L[ℝ] ℂ) y := by
      induction (Finset.univ : Finset (Fin J)) using Finset.cons_induction with
      | empty => simpa using Lp.coeFn_zero (R3 →L[ℝ] ℂ) 2 (volume : Measure R3)
      | cons a s has ih =>
        rw [Finset.sum_cons]
        filter_upwards [Lp.coeFn_add (W a t) (∑ j ∈ s, W j t), ih] with y h1 h2
        rw [h1, Pi.add_apply, h2, Finset.sum_cons]
    have hall : ∀ᵐ y : R3 ∂volume, ∀ j : Fin J, fderiv ℝ (vn j n t) y = (W j t : R3 → R3 →L[ℝ] ℂ) y :=
      ae_all_iff.mpr fun j => hW j t
    filter_upwards [hcoe_sum, hall] with y h1 h2
    change fderiv ℝ (u0 t) y = ((∑ j : Fin J, W j t : R3 →₂[volume] R3 →L[ℝ] ℂ) : R3 → R3 →L[ℝ] ℂ) y
    rw [hfd_sum y, h1]
    exact Finset.sum_congr rfl fun j _ => h2 j
  -- Exact residual identity for u0
  have hRes_eq : ∀ t : ℝ, (fun z : R3 => Complex.I * deriv (fun r => u0 r z) t + Δ (u0 t) z -
      (‖u0 t z‖ ^ 4 : ℝ) * u0 t z) =
      fun z : R3 => (∑ j : Fin J, ((‖vn j n t z‖ ^ 4 : ℝ) : ℂ) * vn j n t z) -
        ((‖∑ j : Fin J, vn j n t z‖ ^ 4 : ℝ) : ℂ) * (∑ j : Fin J, vn j n t z) := fun t => by
    ext z
    have hdt : deriv (fun r => u0 r z) t = ∑ j : Fin J, deriv (fun r => vn j n r z) t := by
      have h : HasDerivAt (fun r => ∑ j : Fin J, vn j n r z) (∑ j : Fin J, deriv (fun r => vn j n r z) t) t :=
        HasDerivAt.fun_sum fun j _ =>
          (((hvn_cd j n).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) t).hasDerivAt
      exact h.deriv
    have hlap : Δ (u0 t) z = ∑ j : Fin J, Δ (vn j n t) z := by
      let b := EuclideanSpace.basisFun (Fin 3) ℝ
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
      simp_rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h2_eq : ∀ (g : R3 → ℂ), ContDiff ℝ ∞ g →
          iteratedFDeriv ℝ 2 g z ![b k, b k] = fderiv ℝ (fun w => fderiv ℝ g w (b k)) z (b k) := fun g hg => by
        have hfd : fderiv ℝ (fun w => fderiv ℝ g w (b k)) z =
            (ContinuousLinearMap.apply ℝ ℂ (b k)).comp (fderiv ℝ (fderiv ℝ g) z) :=
          ((ContinuousLinearMap.apply ℝ ℂ (b k)).hasFDerivAt.comp z
            ((hg.fderiv_right (m := 1) (by change (((1 + 1 : ℕ∞)) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞); exact WithTop.coe_le_coe.mpr le_top)).differentiable one_ne_zero z).hasFDerivAt).fderiv
        rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, iteratedFDeriv_two_apply]; rfl
      have hu0_cd_t : ContDiff ℝ ∞ (u0 t) :=
        ContDiff.sum fun j _ => (hvn_cd j n).comp (contDiff_const.prodMk contDiff_id)
      rw [h2_eq (u0 t) hu0_cd_t]
      rw [Finset.sum_congr rfl fun j _ => h2_eq (vn j n t) ((hvn_cd j n).comp (contDiff_const.prodMk contDiff_id))]
      have hfd1 : (fun w : R3 => fderiv ℝ (u0 t) w (b k)) = fun w => ∑ j : Fin J, fderiv ℝ (vn j n t) w (b k) := by
        ext w
        have h : HasFDerivAt (fun x' => ∑ j : Fin J, vn j n t x') (∑ j : Fin J, fderiv ℝ (vn j n t) w) w :=
          HasFDerivAt.fun_sum fun j _ => (((hvn_cd j n).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) w).hasFDerivAt
        rw [h.fderiv, ContinuousLinearMap.coe_sum', Finset.sum_apply]
      rw [hfd1]
      have hfd2 : HasFDerivAt (fun w : R3 => ∑ j : Fin J, fderiv ℝ (vn j n t) w (b k))
          (∑ j : Fin J, fderiv ℝ (fun w => fderiv ℝ (vn j n t) w (b k)) z) z :=
        HasFDerivAt.fun_sum fun j _ =>
          (((ContinuousLinearMap.apply ℝ ℂ (b k)).differentiable.comp
            ((((hvn_cd j n).comp (contDiff_const.prodMk contDiff_id)).fderiv_right (m := 1) (by change (((1 + 1 : ℕ∞)) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞); exact WithTop.coe_le_coe.mpr le_top)).differentiable one_ne_zero)) z).hasFDerivAt
      rw [hfd2.fderiv, ContinuousLinearMap.coe_sum', Finset.sum_apply]
    have hpde_j : ∀ j : Fin J, Complex.I * deriv (fun r => vn j n r z) t + Δ (vn j n t) z =
        ((‖vn j n t z‖ ^ 4 : ℝ) : ℂ) * vn j n t z := fun j =>
      sub_eq_zero.mp (res_rescale_eq_zero (hv j).1.1 (hv j).2.1 (hψ j n).1 (t₀ n) (τ j n) (x j n) t z)
    rw [hdt, hlap, Finset.mul_sum, ← Finset.sum_add_distrib]
    simp_rw [hpde_j]; rfl
  refine ⟨u0, g₀, ⟨ContDiff.sum fun j _ => hvn_cd j n, fun t => ⟨∑ j : Fin J, vn_sch j n t, funext fun y => ?_⟩, hu0_c0⟩,
    fun y => ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [u0]; rw [schwartz_sum_apply]; exact Finset.sum_congr rfl fun j _ => congrFun (hvn_sch j n t) y
  · dsimp only [g₀, u0]; rw [schwartz_sum_apply]; exact Finset.sum_congr rfl fun j _ => (congrFun (hvn_sch j n (t₀ n)) y).symm
  · have hu0_eq_g0 : u0 (t₀ n) = (g₀ : R3 → ℂ) := funext fun y => by
      dsimp only [g₀, u0]; rw [schwartz_sum_apply]; exact Finset.sum_congr rfl fun j _ => congrFun (hvn_sch j n (t₀ n)) y
    rw [hu0_eq_g0]; exact hN_E n hn_E
  · have hm : Measurable (fun p : ℝ × R3 => ENNReal.ofReal (‖u0 p.1 p.2‖ ^ 10)) :=
      ((ContDiff.sum fun j _ => hvn_cd j n).continuous.norm.pow 10).measurable.ennreal_ofReal
    calc ∫⁻ t in Icc (-l n) (l n), ∫⁻ y : R3, ENNReal.ofReal (‖u0 t y‖ ^ 10)
        ≤ ∫⁻ t : ℝ, ∫⁻ y : R3, ENNReal.ofReal (‖u0 t y‖ ^ 10) := setLIntegral_le_lintegral _ _
      _ = ∫⁻ p : ℝ × R3, ENNReal.ofReal (‖u0 p.1 p.2‖ ^ 10) ∂μST := (lintegral_prod _ hm.aemeasurable).symm
      _ ≤ ENNReal.ofReal (2 * L₀) := hN_L10 n hn_L10
  · exact hN_init n hn_init
  · refine (Finset.sum_le_sum fun k _ => ?_).trans (hN_err n hn_err)
    simp_rw [hRes_eq]
    have hRes_c : Continuous (fun p : ℝ × R3 => fderiv ℝ (fun z : R3 =>
        (∑ j : Fin J, ((‖vn j n p.1 z‖ ^ 4 : ℝ) : ℂ) * vn j n p.1 z) -
        ((‖∑ j : Fin J, vn j n p.1 z‖ ^ 4 : ℝ) : ℂ) * (∑ j : Fin J, vn j n p.1 z)) p.2 (single k 1)) := by
      have hcd_res : ContDiff ℝ ∞ (fun p : ℝ × R3 =>
          (∑ j : Fin J, (vn j n p.1 p.2) ^ 3 * (star (vn j n p.1 p.2)) ^ 2) -
          (∑ j : Fin J, vn j n p.1 p.2) ^ 3 * (star (∑ j : Fin J, vn j n p.1 p.2)) ^ 2) := by
        have hcd_v : ∀ j : Fin J, ContDiff ℝ ∞ (fun p : ℝ × R3 => vn j n p.1 p.2) := fun j => hvn_cd j n
        have hcd_s : ContDiff ℝ ∞ (fun p : ℝ × R3 => ∑ j : Fin J, vn j n p.1 p.2) := ContDiff.sum fun j _ => hcd_v j
        exact (ContDiff.sum fun j _ => ((hcd_v j).pow 3).mul ((Complex.conjCLE.contDiff.comp (hcd_v j)).pow 2)).sub
          ((hcd_s.pow 3).mul ((Complex.conjCLE.contDiff.comp hcd_s).pow 2))
      have heq_f : ∀ p : ℝ × R3,
          fderiv ℝ (fun z : R3 => (∑ j : Fin J, ((‖vn j n p.1 z‖ ^ 4 : ℝ) : ℂ) * vn j n p.1 z) -
            ((‖∑ j : Fin J, vn j n p.1 z‖ ^ 4 : ℝ) : ℂ) * (∑ j : Fin J, vn j n p.1 z)) p.2 (single k 1) =
          fderiv ℝ (fun q : ℝ × R3 =>
            (∑ j : Fin J, (vn j n q.1 q.2) ^ 3 * (star (vn j n q.1 q.2)) ^ 2) -
            (∑ j : Fin J, vn j n q.1 q.2) ^ 3 * (star (∑ j : Fin J, vn j n q.1 q.2)) ^ 2) p (0, single k 1) := fun p => by
        have hfn : (fun z : R3 => (∑ j : Fin J, ((‖vn j n p.1 z‖ ^ 4 : ℝ) : ℂ) * vn j n p.1 z) -
            ((‖∑ j : Fin J, vn j n p.1 z‖ ^ 4 : ℝ) : ℂ) * (∑ j : Fin J, vn j n p.1 z)) =
            (fun q : ℝ × R3 =>
              (∑ j : Fin J, (vn j n q.1 q.2) ^ 3 * (star (vn j n q.1 q.2)) ^ 2) -
              (∑ j : Fin J, vn j n q.1 q.2) ^ 3 * (star (∑ j : Fin J, vn j n q.1 q.2)) ^ 2) ∘
            (fun z : R3 => (p.1, z)) := by
          ext z; dsimp only [Function.comp_apply]
          simp_rw [complex_quintic_eq]
        have haff : HasFDerivAt (fun z : R3 => (p.1, z)) (ContinuousLinearMap.inr ℝ ℝ R3) p.2 :=
          (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
        have hcomp := ((hcd_res.differentiable (by simp)) p).hasFDerivAt.comp p.2 haff
        rw [hfn, hcomp.fderiv]; rfl
      simp_rw [heq_f]
      exact (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), single k 1)).continuous.comp
        ((hcd_res.fderiv_right (m := 1) (by change (((1 + 1 : ℕ∞)) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞); exact WithTop.coe_le_coe.mpr le_top)).continuous)
    have hm : Measurable (fun p : ℝ × R3 => ENNReal.ofReal (‖fderiv ℝ (fun z : R3 =>
        (∑ j : Fin J, ((‖vn j n p.1 z‖ ^ 4 : ℝ) : ℂ) * vn j n p.1 z) -
        ((‖∑ j : Fin J, vn j n p.1 z‖ ^ 4 : ℝ) : ℂ) * (∑ j : Fin J, vn j n p.1 z)) p.2 (single k 1)‖ ^ (10 / 7 : ℝ))) :=
      (hRes_c.norm.rpow_const (fun _ => Or.inr (by norm_num))).measurable.ennreal_ofReal
    calc ∫⁻ t in Icc (-l n) (l n), ∫⁻ y : R3, ENNReal.ofReal (‖fderiv ℝ (fun z : R3 =>
            (∑ j : Fin J, ((‖vn j n t z‖ ^ 4 : ℝ) : ℂ) * vn j n t z) -
            ((‖∑ j : Fin J, vn j n t z‖ ^ 4 : ℝ) : ℂ) * (∑ j : Fin J, vn j n t z)) y (single k 1)‖ ^ (10 / 7 : ℝ))
        ≤ ∫⁻ t : ℝ, ∫⁻ y : R3, ENNReal.ofReal (‖fderiv ℝ (fun z : R3 =>
            (∑ j : Fin J, ((‖vn j n t z‖ ^ 4 : ℝ) : ℂ) * vn j n t z) -
            ((‖∑ j : Fin J, vn j n t z‖ ^ 4 : ℝ) : ℂ) * (∑ j : Fin J, vn j n t z)) y (single k 1)‖ ^ (10 / 7 : ℝ)) :=
          setLIntegral_le_lintegral _ _
      _ = _ := (lintegral_prod _ hm.aemeasurable).symm

end KeraaniH2Proof
end NLSCriticalSubcritR4H2H2Proof

theorem OMA.solution : OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1_H1_R1_H4_R4_H2_R1.H4 :=
  NLSCriticalSubcritR4H2H2Proof.subcrit_r4_h2_h2_main
