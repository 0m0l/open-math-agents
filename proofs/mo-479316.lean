import OMAStatements.S_mo_479316
import Mathlib

open MeasureTheory Complex Real Filter Topology OMA.S_mo_479316
open scoped ENNReal InnerProductSpace FourierTransform SchwartzMap

namespace Mo479316

noncomputable def e2 : Space := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

lemma norm_e2 : ‖e2‖ = 1 := by
  simp [e2]

lemma inner_e2 (z : Space) : ⟪z, e2⟫_ℝ = z 2 := by
  simp [e2, EuclideanSpace.inner_single_right]

lemma norm_sq_space (z : Space) : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three]

/-! ### Section 1: L1 ∩ L2 Plancherel and Parseval -/

section Plancherel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

lemma continuous_fourier_of_integrable {f : V → ℂ} (hf1 : Integrable f) :
    Continuous (𝓕 f) := by
  have heq : 𝓕 f = VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ V) f := by
    ext w
    simp [Real.fourier_eq, VectorFourier.fourierIntegral]
  rw [heq]
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf1

lemma fourier_toLp_ae_eq {f : V → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : V → ℂ) =ᵐ[volume] 𝓕 f := by
  have hsub : (fun ξ : V ↦ ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : V → ℂ) ξ - 𝓕 f ξ) =ᵐ[volume] 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero
    · refine ((Lp.memLp _).locallyIntegrable one_le_two).sub ?_
      exact (continuous_fourier_of_integrable hf1).locallyIntegrable
    · intro g hg_smooth hg_cpt
      have hg1 : HasCompactSupport (Complex.ofRealCLM ∘ g) := hg_cpt.comp_left rfl
      have hg2 : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ g) :=
        Complex.ofRealCLM.contDiff.comp hg_smooth
      let φ : 𝓢(V, ℂ) := hg1.toSchwartzMap hg2
      have hφ_apply : ∀ ξ : V, φ ξ = (g ξ : ℂ) := fun _ ↦ rfl
      have hint1 : Integrable (fun ξ : V ↦ g ξ • ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : V → ℂ) ξ) := by
        have h := (φ.memLp 2 volume).integrable_mul (Lp.memLp (𝓕 (hf2.toLp f)))
        refine h.congr ?_
        filter_upwards with ξ
        simp [hφ_apply, Complex.real_smul]
      have hint2 : Integrable (fun ξ : V ↦ g ξ • 𝓕 f ξ) := by
        have hbdd : Continuous (fun ξ : V ↦ g ξ • 𝓕 f ξ) :=
          hg_smooth.continuous.smul (continuous_fourier_of_integrable hf1)
        exact hbdd.integrable_of_hasCompactSupport (hg_cpt.smul_right)
      have hsplit : ∫ ξ : V, g ξ • (((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : V → ℂ) ξ - 𝓕 f ξ) =
          (∫ ξ : V, g ξ • ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : V → ℂ) ξ) -
          (∫ ξ : V, g ξ • 𝓕 f ξ) := by
        simp_rw [smul_sub]
        exact integral_sub hint1 hint2
      rw [hsplit, sub_eq_zero]
      have hL : ∫ ξ : V, g ξ • ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : V → ℂ) ξ =
          ∫ x : V, (𝓕 φ) x • f x := by
        have h1 : ∫ ξ : V, g ξ • ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : V → ℂ) ξ =
            ∫ ξ : V, φ ξ • ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : V → ℂ) ξ := by
          congr 1
        have h2 : ∫ ξ : V, φ ξ • ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : V → ℂ) ξ =
            ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) φ :=
          (Lp.toTemperedDistribution_apply (𝓕 (hf2.toLp f)) φ).symm
        have h3 : ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) φ =
            ((hf2.toLp f : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) (𝓕 φ) := by
          rw [← Lp.fourier_toTemperedDistribution_eq (hf2.toLp f)]
          rfl
        have h4 : ((hf2.toLp f : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) (𝓕 φ) =
            ∫ x : V, (𝓕 φ) x • (hf2.toLp f : V → ℂ) x :=
          Lp.toTemperedDistribution_apply (hf2.toLp f) (𝓕 φ)
        have h5 : ∫ x : V, (𝓕 φ) x • (hf2.toLp f : V → ℂ) x = ∫ x : V, (𝓕 φ) x • f x := by
          apply integral_congr_ae
          filter_upwards [hf2.coeFn_toLp] with x hx
          rw [hx]
        exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
      rw [hL]
      have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip
        (L := innerₗ V) Real.continuous_fourierChar continuous_inner (φ.integrable (μ := volume)) hf1
      simpa [Real.fourier_eq, VectorFourier.fourierIntegral, hφ_apply, Complex.real_smul,
        SchwartzMap.fourier_coe] using hflip
  filter_upwards [hsub] with ξ hξ
  exact sub_eq_zero.mp hξ

lemma memLp_fourier {f : V → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    MemLp (𝓕 f) 2 volume :=
  (Lp.memLp (𝓕 (hf2.toLp f))).ae_eq (fourier_toLp_ae_eq hf1 hf2)

lemma integral_star_mul_fourier {f g : V → ℂ}
    (hf1 : Integrable f) (hf2 : MemLp f 2)
    (hg1 : Integrable g) (hg2 : MemLp g 2) :
    ∫ ξ : V, star (𝓕 f ξ) * 𝓕 g ξ = ∫ x : V, star (f x) * g x := by
  have h := Lp.inner_fourier_eq (hf2.toLp f) (hg2.toLp g)
  rw [L2.inner_def, L2.inner_def] at h
  have hL : ∫ ξ : V, ⟪((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : V → ℂ) ξ,
      ((𝓕 (hg2.toLp g) : Lp ℂ 2 volume) : V → ℂ) ξ⟫_ℂ =
      ∫ ξ : V, star (𝓕 f ξ) * 𝓕 g ξ := by
    apply integral_congr_ae
    filter_upwards [fourier_toLp_ae_eq hf1 hf2, fourier_toLp_ae_eq hg1 hg2] with ξ h1 h2
    rw [h1, h2, RCLike.inner_apply, Complex.star_def, mul_comm]
  have hR : ∫ x : V, ⟪(hf2.toLp f : V → ℂ) x, (hg2.toLp g : V → ℂ) x⟫_ℂ =
      ∫ x : V, star (f x) * g x := by
    apply integral_congr_ae
    filter_upwards [hf2.coeFn_toLp, hg2.coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, Complex.star_def, mul_comm]
  rw [← hL, ← hR]
  exact h

lemma integral_norm_sq_fourier {f : V → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    ∫ ξ : V, ‖𝓕 f ξ‖ ^ 2 = ∫ x : V, ‖f x‖ ^ 2 := by
  have h := integral_star_mul_fourier hf1 hf2 hf1 hf2
  have hre := congr_arg Complex.re h
  have h1 : (∫ ξ : V, star (𝓕 f ξ) * 𝓕 f ξ).re = ∫ ξ : V, ‖𝓕 f ξ‖ ^ 2 := by
    have hint : Integrable (fun ξ : V ↦ star (𝓕 f ξ) * 𝓕 f ξ) :=
      (memLp_fourier hf1 hf2).star.integrable_mul (memLp_fourier hf1 hf2)
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
    congr 1; ext ξ
    simp [Complex.conj_mul', ← Complex.ofReal_pow]
  have h2 : (∫ x : V, star (f x) * f x).re = ∫ x : V, ‖f x‖ ^ 2 := by
    have hint : Integrable (fun x : V ↦ star (f x) * f x) := hf2.star.integrable_mul hf2
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
    congr 1; ext x
    simp [Complex.conj_mul', ← Complex.ofReal_pow]
  linarith

lemma integrable_norm_mul_fourier {f g : V → ℂ}
    (hf1 : Integrable f) (hf2 : MemLp f 2)
    (hg1 : Integrable g) (hg2 : MemLp g 2) :
    Integrable (fun ξ : V ↦ ‖𝓕 f ξ‖ * ‖𝓕 g ξ‖) :=
  (memLp_fourier hf1 hf2).norm.integrable_mul (memLp_fourier hg1 hg2).norm

lemma integral_norm_mul_fourier_le {f g : V → ℂ}
    (hf1 : Integrable f) (hf2 : MemLp f 2)
    (hg1 : Integrable g) (hg2 : MemLp g 2) :
    ∫ ξ : V, ‖𝓕 f ξ‖ * ‖𝓕 g ξ‖ ≤
      Real.sqrt (∫ x : V, ‖f x‖ ^ 2) * Real.sqrt (∫ x : V, ‖g x‖ ^ 2) := by
  have hF : MemLp (fun ξ : V ↦ ‖𝓕 f ξ‖) (ENNReal.ofReal 2) volume := by
    simpa using (memLp_fourier hf1 hf2).norm
  have hG : MemLp (fun ξ : V ↦ ‖𝓕 g ξ‖) (ENNReal.ofReal 2) volume := by
    simpa using (memLp_fourier hg1 hg2).norm
  have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
    Real.HolderConjugate.two_two (ae_of_all _ fun _ ↦ norm_nonneg _)
    (ae_of_all _ fun _ ↦ norm_nonneg _) hF hG
  have hsqF : (∫ ξ : V, ‖𝓕 f ξ‖ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ = Real.sqrt (∫ x : V, ‖f x‖ ^ 2) := by
    simp_rw [Real.rpow_two, integral_norm_sq_fourier hf1 hf2, Real.sqrt_eq_rpow, one_div]
  have hsqG : (∫ ξ : V, ‖𝓕 g ξ‖ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ = Real.sqrt (∫ x : V, ‖g x‖ ^ 2) := by
    simp_rw [Real.rpow_two, integral_norm_sq_fourier hg1 hg2, Real.sqrt_eq_rpow, one_div]
  simpa only [one_div, hsqF, hsqG] using hcs

end Plancherel

/-! ### Section 2: Schwinger-Gaussian representation -/

section Schwinger

lemma integral_Ioi_rpow_half_exp {b : ℝ} (hb : 0 < b) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ ((1 : ℝ) / 2) * Real.exp (-b * t) =
      b ^ (-(3 : ℝ) / 2) * (Real.sqrt Real.pi / 2) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := (1 : ℝ) / 2) (b := b)
    zero_lt_one (by norm_num) hb
  have hG : Real.Gamma (((1 : ℝ) / 2 + 1) / 1) = Real.sqrt Real.pi / 2 := by
    rw [div_one, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  rw [hG] at h
  simp only [rpow_one, div_one, mul_one] at h
  convert h using 3
  norm_num

lemma integral_Ioi_rpow_three_halves_exp {b : ℝ} (hb : 0 < b) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ ((3 : ℝ) / 2) * Real.exp (-b * t) =
      b ^ (-(5 : ℝ) / 2) * (3 * Real.sqrt Real.pi / 4) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := (3 : ℝ) / 2) (b := b)
    zero_lt_one (by norm_num) hb
  have hG : Real.Gamma (((3 : ℝ) / 2 + 1) / 1) = 3 * Real.sqrt Real.pi / 4 := by
    rw [div_one, show (3 : ℝ) / 2 + 1 = ((1 : ℝ) / 2 + 1) + 1 by ring,
      Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  rw [hG] at h
  simp only [rpow_one, div_one, mul_one] at h
  convert h using 3
  norm_num

lemma integrableOn_Ioi_rpow_half_exp {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ t ^ ((1 : ℝ) / 2) * Real.exp (-b * t)) (Set.Ioi 0) := by
  by_contra h
  have h0 := integral_undef h
  rw [integral_Ioi_rpow_half_exp hb] at h0
  have hpos : 0 < b ^ (-(3 : ℝ) / 2) * (Real.sqrt Real.pi / 2) := by positivity
  linarith

lemma integrableOn_Ioi_rpow_three_halves_exp {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ t ^ ((3 : ℝ) / 2) * Real.exp (-b * t)) (Set.Ioi 0) := by
  by_contra h
  have h0 := integral_undef h
  rw [integral_Ioi_rpow_three_halves_exp hb] at h0
  have hpos : 0 < b ^ (-(5 : ℝ) / 2) * (3 * Real.sqrt Real.pi / 4) := by positivity
  linarith

noncomputable def gKernel (t : ℝ) (z : Space) : ℝ :=
  (2 / Real.sqrt Real.pi) * t ^ ((1 : ℝ) / 2) * (2 * t * (z 2) ^ 2 - 1) *
    Real.exp (-t * ‖z‖ ^ 2)

lemma gKernel_split (t : ℝ) (ht : 0 ≤ t) (z : Space) :
    gKernel t z =
      (4 / Real.sqrt Real.pi) * (z 2) ^ 2 * (t ^ ((3 : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2) * t)) -
      (2 / Real.sqrt Real.pi) * (t ^ ((1 : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2) * t)) := by
  unfold gKernel
  have hpow : t ^ ((3 : ℝ) / 2) = t ^ ((1 : ℝ) / 2) * t := by
    rw [show (3 : ℝ) / 2 = (1 : ℝ) / 2 + 1 by ring, Real.rpow_add_one' ht (by norm_num)]
  rw [hpow, show -(‖z‖ ^ 2) * t = -t * ‖z‖ ^ 2 by ring]
  ring

lemma integrableOn_gKernel {z : Space} (hz : z ≠ 0) :
    IntegrableOn (fun t : ℝ ↦ gKernel t z) (Set.Ioi 0) := by
  have hb : 0 < ‖z‖ ^ 2 := by positivity
  have h1 : IntegrableOn
      (fun t : ℝ ↦ (4 / Real.sqrt Real.pi) * (z 2) ^ 2 *
        (t ^ ((3 : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2) * t))) (Set.Ioi 0) :=
    (integrableOn_Ioi_rpow_three_halves_exp hb).const_mul _
  have h2 : IntegrableOn
      (fun t : ℝ ↦ (2 / Real.sqrt Real.pi) *
        (t ^ ((1 : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2) * t))) (Set.Ioi 0) :=
    (integrableOn_Ioi_rpow_half_exp hb).const_mul _
  exact (h1.sub h2).congr_fun (fun t ht ↦ (gKernel_split t (le_of_lt ht) z).symm) measurableSet_Ioi

lemma integral_Ioi_gKernel {z : Space} (hz : z ≠ 0) :
    ∫ t in Set.Ioi (0 : ℝ), gKernel t z = directionalKernel z e2 := by
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hb : 0 < ‖z‖ ^ 2 := by positivity
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), gKernel t z =
      ∫ t in Set.Ioi (0 : ℝ),
        ((4 / Real.sqrt Real.pi) * (z 2) ^ 2 * (t ^ ((3 : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2) * t)) -
         (2 / Real.sqrt Real.pi) * (t ^ ((1 : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2) * t))) :=
    setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ gKernel_split t (le_of_lt ht) z)
  rw [hcongr, integral_sub
    ((integrableOn_Ioi_rpow_three_halves_exp hb).const_mul _)
    ((integrableOn_Ioi_rpow_half_exp hb).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_Ioi_rpow_three_halves_exp hb, integral_Ioi_rpow_half_exp hb]
  have hp3 : (‖z‖ ^ 2) ^ (-(3 : ℝ) / 2) = ‖z‖ ^ (-3 : ℤ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnz.le, ← Real.rpow_intCast]
    congr 1; norm_num
  have hp5 : (‖z‖ ^ 2) ^ (-(5 : ℝ) / 2) = ‖z‖ ^ (-5 : ℤ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnz.le, ← Real.rpow_intCast]
    congr 1; norm_num
  rw [hp3, hp5, directionalKernel, inner_e2, norm_e2]
  have hspi : Real.sqrt Real.pi ≠ 0 := by positivity
  have hzn : ‖z‖ ≠ 0 := hnz.ne'
  simp only [one_pow, mul_one, zpow_neg, zpow_ofNat]
  field_simp

lemma integral_Ioi_abs_gKernel_le {z : Space} (hz : z ≠ 0) :
    ∫ t in Set.Ioi (0 : ℝ), |gKernel t z| ≤ 4 / ‖z‖ ^ 3 := by
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hb : 0 < ‖z‖ ^ 2 := by positivity
  have hz2 : (z 2) ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [norm_sq_space]; nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  let F : ℝ → ℝ := fun t ↦
    (4 / Real.sqrt Real.pi) * ‖z‖ ^ 2 * (t ^ ((3 : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2) * t)) +
    (2 / Real.sqrt Real.pi) * (t ^ ((1 : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2) * t))
  have hF_int : IntegrableOn F (Set.Ioi 0) :=
    ((integrableOn_Ioi_rpow_three_halves_exp hb).const_mul _).add
      ((integrableOn_Ioi_rpow_half_exp hb).const_mul _)
  have hle : ∀ t ∈ Set.Ioi (0 : ℝ), |gKernel t z| ≤ F t := by
    intro t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    rw [gKernel_split t ht0 z]
    refine (abs_sub _ _).trans ?_
    have h1 : |(4 / Real.sqrt Real.pi) * (z 2) ^ 2 *
        (t ^ ((3 : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2) * t))| ≤
        (4 / Real.sqrt Real.pi) * ‖z‖ ^ 2 *
        (t ^ ((3 : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2) * t)) := by
      rw [abs_of_nonneg (by positivity)]
      gcongr
    have h2 : |(2 / Real.sqrt Real.pi) * (t ^ ((1 : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2) * t))| =
        (2 / Real.sqrt Real.pi) * (t ^ ((1 : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2) * t)) :=
      abs_of_nonneg (by positivity)
    linarith
  have hstep : ∫ t in Set.Ioi (0 : ℝ), |gKernel t z| ≤ ∫ t in Set.Ioi (0 : ℝ), F t :=
    setIntegral_mono_on (integrableOn_gKernel hz).abs hF_int measurableSet_Ioi hle
  refine hstep.trans_eq ?_
  change ∫ t in Set.Ioi (0 : ℝ),
    ((4 / Real.sqrt Real.pi) * ‖z‖ ^ 2 * (t ^ ((3 : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2) * t)) +
     (2 / Real.sqrt Real.pi) * (t ^ ((1 : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2) * t))) = 4 / ‖z‖ ^ 3
  rw [integral_add
    ((integrableOn_Ioi_rpow_three_halves_exp hb).const_mul _)
    ((integrableOn_Ioi_rpow_half_exp hb).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_Ioi_rpow_three_halves_exp hb, integral_Ioi_rpow_half_exp hb]
  have hp3 : (‖z‖ ^ 2) ^ (-(3 : ℝ) / 2) = ‖z‖ ^ (-3 : ℤ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnz.le, ← Real.rpow_intCast]
    congr 1; norm_num
  have hp5 : (‖z‖ ^ 2) ^ (-(5 : ℝ) / 2) = ‖z‖ ^ (-5 : ℤ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnz.le, ← Real.rpow_intCast]
    congr 1; norm_num
  rw [hp3, hp5]
  have hspi : Real.sqrt Real.pi ≠ 0 := by positivity
  have hzn : ‖z‖ ≠ 0 := hnz.ne'
  simp only [zpow_neg, zpow_ofNat]
  field_simp
  ring

/-! 1D Gaussian moment identities via FTC on ℝ -/

lemma norm_pow_mul_cexp_quad_le {a : ℝ} (ha : 0 < a) (y : ℝ) (n : ℕ) (hn : n ≤ 2) (u : ℝ) :
    ‖(u : ℂ) ^ n * Complex.exp (-(a : ℂ) * u ^ 2 + 2 * Real.pi * I * y * u)‖ ≤
      (1 + 2 / a) * Real.exp (-(a / 2) * u ^ 2) := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  have hre : (-(a : ℂ) * (u : ℂ) ^ 2 + 2 * Real.pi * I * (y : ℂ) * (u : ℂ)).re = -a * u ^ 2 := by
    simp [Complex.add_re, Complex.mul_re, sq]
  rw [hre]
  have hexp : (a / 2) * u ^ 2 + 1 ≤ Real.exp ((a / 2) * u ^ 2) := Real.add_one_le_exp _
  have hu2 : u ^ 2 * Real.exp (-a * u ^ 2) ≤ (2 / a) * Real.exp (-(a / 2) * u ^ 2) := by
    have hsplit : Real.exp (-a * u ^ 2) = Real.exp (-(a / 2) * u ^ 2) * Real.exp (-((a / 2) * u ^ 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, Real.exp_neg]
    have h1 : u ^ 2 * (Real.exp ((a / 2) * u ^ 2))⁻¹ ≤ 2 / a := by
      rw [mul_inv_le_iff₀ (Real.exp_pos _)]
      have : (2 / a) * ((a / 2) * u ^ 2 + 1) = u ^ 2 + 2 / a := by field_simp
      nlinarith [div_pos two_pos ha]
    nlinarith [Real.exp_pos (-(a / 2) * u ^ 2)]
  have h0 : Real.exp (-a * u ^ 2) ≤ Real.exp (-(a / 2) * u ^ 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg u]
  interval_cases n
  · simp only [pow_zero, one_mul]
    nlinarith [Real.exp_pos (-(a / 2) * u ^ 2), div_pos two_pos ha]
  · simp only [pow_one]
    have habs : |u| ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg (|u| - 1), sq_abs u]
    nlinarith [mul_le_mul_of_nonneg_right habs (Real.exp_pos (-a * u ^ 2)).le]
  · rw [sq_abs]
    nlinarith [Real.exp_pos (-(a / 2) * u ^ 2)]

lemma integrable_pow_mul_cexp_quad {a : ℝ} (ha : 0 < a) (y : ℝ) (n : ℕ) (hn : n ≤ 2) :
    Integrable (fun u : ℝ ↦ (u : ℂ) ^ n * Complex.exp (-(a : ℂ) * u ^ 2 + 2 * Real.pi * I * y * u)) := by
  have hdom : Integrable (fun u : ℝ ↦ (1 + 2 / a) * Real.exp (-(a / 2) * u ^ 2)) :=
    (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  exact hdom.mono' (by fun_prop) (ae_of_all _ fun u ↦ norm_pow_mul_cexp_quad_le ha y n hn u)

lemma tendsto_pow_mul_cexp_quad_atTop {a : ℝ} (ha : 0 < a) (y : ℝ) (n : ℕ) (hn : n ≤ 2) :
    Tendsto (fun u : ℝ ↦ (u : ℂ) ^ n * Complex.exp (-(a : ℂ) * u ^ 2 + 2 * Real.pi * I * y * u))
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (norm_pow_mul_cexp_quad_le ha y n hn) ?_
  have h1 : Tendsto (fun u : ℝ ↦ -(a / 2) * u ^ 2) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg (by linarith)).mpr (tendsto_pow_atTop two_ne_zero)
  simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (1 + 2 / a)

lemma tendsto_pow_mul_cexp_quad_atBot {a : ℝ} (ha : 0 < a) (y : ℝ) (n : ℕ) (hn : n ≤ 2) :
    Tendsto (fun u : ℝ ↦ (u : ℂ) ^ n * Complex.exp (-(a : ℂ) * u ^ 2 + 2 * Real.pi * I * y * u))
      atBot (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (norm_pow_mul_cexp_quad_le ha y n hn) ?_
  have hsq : Tendsto (fun u : ℝ ↦ u ^ 2) atBot atTop := by
    have : Tendsto (fun u : ℝ ↦ (-u) ^ 2) atBot atTop :=
      (tendsto_pow_atTop two_ne_zero).comp tendsto_neg_atBot_atTop
    simpa [neg_sq] using this
  have h1 : Tendsto (fun u : ℝ ↦ -(a / 2) * u ^ 2) atBot atBot :=
    (tendsto_const_mul_atBot_of_neg (by linarith)).mpr hsq
  simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (1 + 2 / a)

lemma integral_sq_mul_cexp_quad {a : ℝ} (ha : 0 < a) (y : ℝ) :
    ∫ u : ℝ, (u : ℂ) ^ 2 * Complex.exp (-(a : ℂ) * u ^ 2 + 2 * Real.pi * I * y * u) =
      ((2 * (a : ℂ) + (2 * Real.pi * I * y) ^ 2) / (4 * (a : ℂ) ^ 2)) *
        ∫ u : ℝ, Complex.exp (-(a : ℂ) * u ^ 2 + 2 * Real.pi * I * y * u) := by
  let c : ℂ := 2 * Real.pi * I * y
  let E : ℝ → ℂ := fun u ↦ Complex.exp (-(a : ℂ) * u ^ 2 + c * u)
  have hE0 : Integrable E := by
    simpa [E, c] using integrable_pow_mul_cexp_quad ha y 0 (by omega)
  have hE1 : Integrable (fun u : ℝ ↦ (u : ℂ) * E u) := by
    simpa [E, c] using integrable_pow_mul_cexp_quad ha y 1 (by omega)
  have hE2 : Integrable (fun u : ℝ ↦ (u : ℂ) ^ 2 * E u) := by
    simpa [E, c] using integrable_pow_mul_cexp_quad ha y 2 (by omega)
  have hdE : ∀ u : ℝ, HasDerivAt E ((-2 * (a : ℂ) * (u : ℂ) + c) * E u) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ ↦ -(a : ℂ) * (x : ℂ) ^ 2 + c * (x : ℂ))
        (-2 * (a : ℂ) * (u : ℂ) + c) u := by
      have hx : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 u := by
        simpa using (hasDerivAt_id u).ofReal_comp
      have hsq : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ 2) (2 * (u : ℂ)) u := by
        have hmul := hx.mul hx
        have hf : (fun x : ℝ ↦ (x : ℂ) ^ 2) = fun x : ℝ ↦ (x : ℂ) * (x : ℂ) := by ext x; ring
        have hval : 1 * (u : ℂ) + (u : ℂ) * 1 = 2 * (u : ℂ) := by ring
        rw [hf, ← hval]
        exact hmul
      have h1a : HasDerivAt (fun x : ℝ ↦ -(a : ℂ) * (x : ℂ) ^ 2) (-(a : ℂ) * (2 * (u : ℂ))) u :=
        hsq.const_mul (-(a : ℂ))
      have h1b : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) (c * 1) u := hx.const_mul c
      have hcomb := h1a.add h1b
      have hval : -(a : ℂ) * (2 * (u : ℂ)) + c * 1 = -2 * (a : ℂ) * (u : ℂ) + c := by ring
      rw [hval] at hcomb
      exact hcomb
    simpa [E, mul_comm] using h1.cexp
  have hlim0_top : Tendsto E atTop (𝓝 0) := by
    simpa [E, c] using tendsto_pow_mul_cexp_quad_atTop ha y 0 (by omega)
  have hlim0_bot : Tendsto E atBot (𝓝 0) := by
    simpa [E, c] using tendsto_pow_mul_cexp_quad_atBot ha y 0 (by omega)
  have hint0 : ∫ u : ℝ, (-2 * (a : ℂ) * (u : ℂ) + c) * E u = 0 := by
    have hI : Integrable (fun u : ℝ ↦ (-2 * (a : ℂ) * (u : ℂ) + c) * E u) := by
      have : (fun u : ℝ ↦ (-2 * (a : ℂ) * (u : ℂ) + c) * E u) =
          fun u : ℝ ↦ (-2 * (a : ℂ)) * ((u : ℂ) * E u) + c * E u := by ext u; ring
      rw [this]
      exact (hE1.const_mul _).add (hE0.const_mul _)
    simpa using integral_of_hasDerivAt_of_tendsto hdE hI hlim0_bot hlim0_top
  have hstep1 : 2 * (a : ℂ) * (∫ u : ℝ, (u : ℂ) * E u) = c * (∫ u : ℝ, E u) := by
    have hrewrite : ∫ u : ℝ, (-2 * (a : ℂ) * (u : ℂ) + c) * E u =
        (-2 * (a : ℂ)) * (∫ u : ℝ, (u : ℂ) * E u) + c * (∫ u : ℝ, E u) := by
      have : (fun u : ℝ ↦ (-2 * (a : ℂ) * (u : ℂ) + c) * E u) =
          fun u : ℝ ↦ (-2 * (a : ℂ)) * ((u : ℂ) * E u) + c * E u := by ext u; ring
      rw [this, integral_add (hE1.const_mul _) (hE0.const_mul _),
        integral_const_mul, integral_const_mul]
    rw [hrewrite] at hint0
    linear_combination -hint0
  have hdF : ∀ u : ℝ, HasDerivAt (fun x : ℝ ↦ (x : ℂ) * E x)
      ((1 + c * (u : ℂ) - 2 * (a : ℂ) * (u : ℂ) ^ 2) * E u) u := by
    intro u
    have hx : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 u := by
      simpa using (hasDerivAt_id u).ofReal_comp
    have hm := hx.mul (hdE u)
    have hval : 1 * E u + (u : ℂ) * ((-2 * (a : ℂ) * (u : ℂ) + c) * E u) =
        (1 + c * (u : ℂ) - 2 * (a : ℂ) * (u : ℂ) ^ 2) * E u := by ring
    rw [hval] at hm
    exact hm
  have hlim1_top : Tendsto (fun u : ℝ ↦ (u : ℂ) * E u) atTop (𝓝 0) := by
    simpa [E, c] using tendsto_pow_mul_cexp_quad_atTop ha y 1 (by omega)
  have hlim1_bot : Tendsto (fun u : ℝ ↦ (u : ℂ) * E u) atBot (𝓝 0) := by
    simpa [E, c] using tendsto_pow_mul_cexp_quad_atBot ha y 1 (by omega)
  have hint1 : ∫ u : ℝ, (1 + c * (u : ℂ) - 2 * (a : ℂ) * (u : ℂ) ^ 2) * E u = 0 := by
    have hI : Integrable (fun u : ℝ ↦ (1 + c * (u : ℂ) - 2 * (a : ℂ) * (u : ℂ) ^ 2) * E u) := by
      have : (fun u : ℝ ↦ (1 + c * (u : ℂ) - 2 * (a : ℂ) * (u : ℂ) ^ 2) * E u) =
          fun u : ℝ ↦ (E u + c * ((u : ℂ) * E u)) - (2 * (a : ℂ)) * ((u : ℂ) ^ 2 * E u) := by
        ext u; ring
      rw [this]
      exact (hE0.add (hE1.const_mul _)).sub (hE2.const_mul _)
    simpa using integral_of_hasDerivAt_of_tendsto hdF hI hlim1_bot hlim1_top
  have hstep2 : 2 * (a : ℂ) * (∫ u : ℝ, (u : ℂ) ^ 2 * E u) =
      (∫ u : ℝ, E u) + c * (∫ u : ℝ, (u : ℂ) * E u) := by
    have h01 : Integrable (fun u : ℝ ↦ E u + c * ((u : ℂ) * E u)) := hE0.add (hE1.const_mul _)
    have hrewrite : ∫ u : ℝ, (1 + c * (u : ℂ) - 2 * (a : ℂ) * (u : ℂ) ^ 2) * E u =
        (∫ u : ℝ, E u) + c * (∫ u : ℝ, (u : ℂ) * E u) -
          (2 * (a : ℂ)) * (∫ u : ℝ, (u : ℂ) ^ 2 * E u) := by
      have : (fun u : ℝ ↦ (1 + c * (u : ℂ) - 2 * (a : ℂ) * (u : ℂ) ^ 2) * E u) =
          fun u : ℝ ↦ (E u + c * ((u : ℂ) * E u)) - (2 * (a : ℂ)) * ((u : ℂ) ^ 2 * E u) := by
        ext u; ring
      rw [this, integral_sub h01 (hE2.const_mul _),
        integral_add hE0 (hE1.const_mul _), integral_const_mul, integral_const_mul]
    rw [hrewrite] at hint1
    linear_combination -hint1
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hstep3 : 4 * (a : ℂ) ^ 2 * (∫ u : ℝ, (u : ℂ) ^ 2 * E u) =
      (2 * (a : ℂ) + c ^ 2) * (∫ u : ℝ, E u) := by
    linear_combination 2 * (a : ℂ) * hstep2 + c * hstep1
  change ∫ u : ℝ, (u : ℂ) ^ 2 * E u = ((2 * (a : ℂ) + c ^ 2) / (4 * (a : ℂ) ^ 2)) * ∫ u : ℝ, E u
  field_simp [haC]
  linear_combination hstep3

lemma integral_cexp_gaussian_1d {t : ℝ} (ht : 0 < t) (y : ℝ) :
    ∫ u : ℝ, Complex.exp (-((Real.pi ^ 2 / t : ℝ) : ℂ) * u ^ 2 + 2 * Real.pi * I * y * u) =
      ((Real.sqrt (t / Real.pi) : ℝ) : ℂ) * Complex.exp (-((t * y ^ 2 : ℝ) : ℂ)) := by
  have hb : 0 < (((Real.pi ^ 2 / t : ℝ) : ℂ)).re := by
    rw [Complex.ofReal_re]; positivity
  have h := fourierIntegral_gaussian hb (2 * Real.pi * y)
  have hL : ∫ u : ℝ, Complex.exp (-((Real.pi ^ 2 / t : ℝ) : ℂ) * u ^ 2 + 2 * Real.pi * I * y * u) =
      ∫ u : ℝ, Complex.exp (I * (2 * Real.pi * y) * u) *
        Complex.exp (-((Real.pi ^ 2 / t : ℝ) : ℂ) * u ^ 2) := by
    congr 1; ext u
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hL, h]
  have h1 : ((Real.pi : ℂ) / ((Real.pi ^ 2 / t : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (t / Real.pi) : ℝ) : ℂ) := by
    have hdiv : (Real.pi : ℂ) / ((Real.pi ^ 2 / t : ℝ) : ℂ) = ((t / Real.pi : ℝ) : ℂ) := by
      push_cast
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      field_simp
    rw [hdiv, show (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) by norm_num,
      ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ t / Real.pi),
      ← Real.sqrt_eq_rpow]
  have h2 : -((2 * (Real.pi : ℂ) * y) ^ 2) / (4 * ((Real.pi ^ 2 / t : ℝ) : ℂ)) =
      -((t * y ^ 2 : ℝ) : ℂ) := by
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    field_simp
    ring
  rw [h1, h2]

noncomputable def wKernel (t : ℝ) (ξ : Space) : ℂ :=
  -4 * (Real.pi : ℂ) ^ 3 * ((ξ 2 : ℂ) ^ 2 / (t : ℂ) ^ 2) *
    Complex.exp (-((Real.pi ^ 2 * ‖ξ‖ ^ 2 / t : ℝ) : ℂ))

lemma integrable_wKernel {t : ℝ} (ht : 0 < t) :
    Integrable (fun ξ : Space ↦ wKernel t ξ) := by
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  have ha : 0 < Real.pi ^ 2 / t := by positivity
  let f : Fin 3 → ℝ → ℂ := fun i u ↦
    if i = 2 then (-4 * (Real.pi : ℂ) ^ 3 / (t : ℂ) ^ 2) * ((u : ℂ) ^ 2 *
      Complex.exp (-((Real.pi ^ 2 / t : ℝ) : ℂ) * u ^ 2))
    else Complex.exp (-((Real.pi ^ 2 / t : ℝ) : ℂ) * u ^ 2)
  have hf : ∀ i : Fin 3, Integrable (f i) := by
    intro i
    by_cases hi : i = 2
    · simp only [f, hi, ↓reduceIte]
      simpa using (integrable_pow_mul_cexp_quad ha 0 2 (by omega)).const_mul _
    · simp only [f, hi, ↓reduceIte]
      simpa using integrable_pow_mul_cexp_quad ha 0 0 (by omega)
  have hprod := Integrable.fintype_prod hf
  refine hprod.congr (ae_of_all _ fun v ↦ ?_)
  simp only [Function.comp_def, wKernel, Fin.prod_univ_three, f, Fin.isValue]
  simp only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte]
  have hnorm : ‖(WithLp.toLp 2 v : Space)‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 :=
    norm_sq_space (WithLp.toLp 2 v)
  rw [hnorm]
  have hexp : Complex.exp (-((Real.pi ^ 2 / t : ℝ) : ℂ) * (v 0 : ℂ) ^ 2) *
      Complex.exp (-((Real.pi ^ 2 / t : ℝ) : ℂ) * (v 1 : ℂ) ^ 2) *
      Complex.exp (-((Real.pi ^ 2 / t : ℝ) : ℂ) * (v 2 : ℂ) ^ 2) =
      Complex.exp (-((Real.pi ^ 2 * ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2) / t : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hv2 : ((WithLp.toLp 2 v : Space) 2 : ℂ) = (v 2 : ℂ) := rfl
  rw [hv2]
  calc
    Complex.exp (-((Real.pi ^ 2 / t : ℝ) : ℂ) * (v 0 : ℂ) ^ 2) *
      Complex.exp (-((Real.pi ^ 2 / t : ℝ) : ℂ) * (v 1 : ℂ) ^ 2) *
      (-4 * (Real.pi : ℂ) ^ 3 / (t : ℂ) ^ 2 *
        ((v 2 : ℂ) ^ 2 * Complex.exp (-((Real.pi ^ 2 / t : ℝ) : ℂ) * (v 2 : ℂ) ^ 2)))
      = (-4 * (Real.pi : ℂ) ^ 3 * ((v 2 : ℂ) ^ 2 / (t : ℂ) ^ 2)) *
        (Complex.exp (-((Real.pi ^ 2 / t : ℝ) : ℂ) * (v 0 : ℂ) ^ 2) *
          Complex.exp (-((Real.pi ^ 2 / t : ℝ) : ℂ) * (v 1 : ℂ) ^ 2) *
          Complex.exp (-((Real.pi ^ 2 / t : ℝ) : ℂ) * (v 2 : ℂ) ^ 2)) := by ring
    _ = _ := by rw [hexp]

lemma gKernel_eq_fourier_integral {t : ℝ} (ht : 0 < t) (z : Space) :
    (gKernel t z : ℂ) =
      ∫ ξ : Space, wKernel t ξ * (Real.fourierChar ⟪z, ξ⟫_ℝ : ℂ) := by
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  let f : Fin 3 → ℝ → ℂ := fun i u ↦
    if i = 2 then (-4 * (Real.pi : ℂ) ^ 3 / (t : ℂ) ^ 2) * ((u : ℂ) ^ 2 *
      Complex.exp (-((Real.pi ^ 2 / t : ℝ) : ℂ) * u ^ 2 + 2 * Real.pi * I * (z 2) * u))
    else Complex.exp (-((Real.pi ^ 2 / t : ℝ) : ℂ) * u ^ 2 + 2 * Real.pi * I * (z i) * u)
  have heq : (fun v : Fin 3 → ℝ ↦
      wKernel t (WithLp.toLp 2 v) * (Real.fourierChar ⟪z, WithLp.toLp 2 v⟫_ℝ : ℂ)) =
      fun v ↦ ∏ i : Fin 3, f i (v i) := by
    ext v
    simp only [wKernel, Fin.prod_univ_three, f, Fin.isValue]
    simp only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte]
    rw [Real.fourierChar_apply]
    have hnorm : ‖(WithLp.toLp 2 v : Space)‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 :=
      norm_sq_space (WithLp.toLp 2 v)
    have hinner : ⟪z, WithLp.toLp 2 v⟫_ℝ = z 0 * v 0 + z 1 * v 1 + z 2 * v 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [RCLike.inner_apply, mul_comm]
    rw [hnorm, hinner]
    have hv2 : ((WithLp.toLp 2 v : Space) 2 : ℂ) = (v 2 : ℂ) := rfl
    rw [hv2]
    have hexp : Complex.exp (-((Real.pi ^ 2 * ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2) / t : ℝ) : ℂ)) *
        Complex.exp (↑(2 * Real.pi * (z 0 * v 0 + z 1 * v 1 + z 2 * v 2)) * I) =
        Complex.exp (-((Real.pi ^ 2 / t : ℝ) : ℂ) * (v 0 : ℂ) ^ 2 + 2 * Real.pi * I * (z 0) * (v 0)) *
        Complex.exp (-((Real.pi ^ 2 / t : ℝ) : ℂ) * (v 1 : ℂ) ^ 2 + 2 * Real.pi * I * (z 1) * (v 1)) *
        Complex.exp (-((Real.pi ^ 2 / t : ℝ) : ℂ) * (v 2 : ℂ) ^ 2 + 2 * Real.pi * I * (z 2) * (v 2)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    calc
      -4 * (Real.pi : ℂ) ^ 3 * ((v 2 : ℂ) ^ 2 / (t : ℂ) ^ 2) *
          Complex.exp (-((Real.pi ^ 2 * ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2) / t : ℝ) : ℂ)) *
          Complex.exp (↑(2 * Real.pi * (z 0 * v 0 + z 1 * v 1 + z 2 * v 2)) * I)
        = (-4 * (Real.pi : ℂ) ^ 3 * ((v 2 : ℂ) ^ 2 / (t : ℂ) ^ 2)) *
          (Complex.exp (-((Real.pi ^ 2 * ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2) / t : ℝ) : ℂ)) *
          Complex.exp (↑(2 * Real.pi * (z 0 * v 0 + z 1 * v 1 + z 2 * v 2)) * I)) := by ring
      _ = _ := by rw [hexp]; ring
  rw [heq, integral_fintype_prod_volume_eq_prod]
  simp only [Fin.prod_univ_three, f, Fin.isValue]
  simp only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte]
  rw [integral_const_mul, integral_sq_mul_cexp_quad (by positivity) (z 2),
    integral_cexp_gaussian_1d ht (z 0), integral_cexp_gaussian_1d ht (z 1),
    integral_cexp_gaussian_1d ht (z 2)]
  unfold gKernel
  rw [norm_sq_space]
  have hexp : Complex.exp (-((t * (z 0) ^ 2 : ℝ) : ℂ)) *
      Complex.exp (-((t * (z 1) ^ 2 : ℝ) : ℂ)) *
      Complex.exp (-((t * (z 2) ^ 2 : ℝ) : ℂ)) =
      Complex.exp (-((t * ((z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have hsqrt : (Real.sqrt (t / Real.pi)) ^ 3 = t * Real.sqrt t / (Real.pi * Real.sqrt Real.pi) := by
    rw [Real.sqrt_div ht.le, div_pow,
      show (Real.sqrt t) ^ 3 = (Real.sqrt t) ^ 2 * Real.sqrt t by ring,
      show (Real.sqrt Real.pi) ^ 3 = (Real.sqrt Real.pi) ^ 2 * Real.sqrt Real.pi by ring,
      Real.sq_sqrt ht.le, Real.sq_sqrt Real.pi_pos.le]
  have hsqrt_rpow : t ^ ((1 : ℝ) / 2) = Real.sqrt t := (Real.sqrt_eq_rpow t).symm
  rw [hsqrt_rpow]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hspi : (Real.sqrt Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hsqrtC : ((Real.sqrt (t / Real.pi) : ℝ) : ℂ) ^ 3 =
      (t : ℂ) * (Real.sqrt t : ℂ) / ((Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ)) := by
    exact_mod_cast hsqrt
  have hfactor : ((Real.sqrt (t / Real.pi) : ℝ) : ℂ) * Complex.exp (-((t * (z 0) ^ 2 : ℝ) : ℂ)) *
      (((Real.sqrt (t / Real.pi) : ℝ) : ℂ) * Complex.exp (-((t * (z 1) ^ 2 : ℝ) : ℂ))) *
      (-4 * (Real.pi : ℂ) ^ 3 / (t : ℂ) ^ 2 *
        ((2 * (((Real.pi ^ 2 / t : ℝ) : ℂ)) + (2 * Real.pi * I * (z 2)) ^ 2) /
          (4 * (((Real.pi ^ 2 / t : ℝ) : ℂ)) ^ 2) *
          (((Real.sqrt (t / Real.pi) : ℝ) : ℂ) * Complex.exp (-((t * (z 2) ^ 2 : ℝ) : ℂ))))) =
      (((Real.sqrt (t / Real.pi) : ℝ) : ℂ) ^ 3 * (-4 * (Real.pi : ℂ) ^ 3 / (t : ℂ) ^ 2) *
        ((2 * (((Real.pi ^ 2 / t : ℝ) : ℂ)) + (2 * Real.pi * I * (z 2)) ^ 2) /
          (4 * (((Real.pi ^ 2 / t : ℝ) : ℂ)) ^ 2))) *
      (Complex.exp (-((t * (z 0) ^ 2 : ℝ) : ℂ)) *
        Complex.exp (-((t * (z 1) ^ 2 : ℝ) : ℂ)) *
        Complex.exp (-((t * (z 2) ^ 2 : ℝ) : ℂ))) := by ring
  rw [hfactor, hexp, hsqrtC]
  push_cast
  have hEeq : Complex.exp (-(t : ℂ) * ((z 0 : ℂ) ^ 2 + (z 1 : ℂ) ^ 2 + (z 2 : ℂ) ^ 2)) =
      Complex.exp (-((t : ℂ) * ((z 0 : ℂ) ^ 2 + (z 1 : ℂ) ^ 2 + (z 2 : ℂ) ^ 2))) := by
    congr 1; ring
  rw [hEeq]
  congr 1
  field_simp [hpi, hspi, htC]
  ring_nf
  simp only [Complex.I_sq]
  ring

lemma integral_Ioi_inv_sq_exp {b : ℝ} (hb : 0 < b) :
    ∫ t in Set.Ioi (0 : ℝ), (1 / t ^ 2) * Real.exp (-b / t) = 1 / b := by
  let H : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else (1 / b) * Real.exp (-b / t)
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt H ((1 / t ^ 2) * Real.exp (-b / t)) t := by
    intro t ht
    have ht0 : 0 < t := ht
    have hlocally : H =ᶠ[𝓝 t] fun x ↦ (1 / b) * Real.exp (-b / x) := by
      filter_upwards [Ioi_mem_nhds ht0] with x hx
      have hx0 : 0 < x := hx
      simp [H, not_le.mpr hx0]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hlocally
    have h1 : HasDerivAt (fun x : ℝ ↦ -b / x) (b / t ^ 2) t := by
      have hi : HasDerivAt (fun x : ℝ ↦ (-b) * x⁻¹) ((-b) * (-(t ^ 2)⁻¹)) t :=
        (hasDerivAt_inv ht0.ne').const_mul (-b)
      have heq_f : (fun x : ℝ ↦ -b / x) = fun x : ℝ ↦ (-b) * x⁻¹ := by ext x; ring
      rw [heq_f]
      convert hi using 1
      ring
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 / b) * Real.exp (-b / x))
        ((1 / b) * (Real.exp (-b / t) * (b / t ^ 2))) t := h1.exp.const_mul (1 / b)
    have hval : (1 / b) * (Real.exp (-b / t) * (b / t ^ 2)) = (1 / t ^ 2) * Real.exp (-b / t) := by
      field_simp [hb.ne', ht0.ne']
    rw [hval] at h2
    exact h2
  have hcont : ContinuousWithinAt H (Set.Ici 0) 0 := by
    rw [ContinuousWithinAt, show H 0 = 0 by simp [H]]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have htend : Tendsto (fun t : ℝ ↦ (1 / b) * Real.exp (-b / t)) (𝓝[>] 0) (𝓝 0) := by
      have hdiv : Tendsto (fun t : ℝ ↦ -b / t) (𝓝[>] 0) atBot := by
        simpa [div_eq_mul_inv] using
          tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (neg_lt_zero.mpr hb)
      simpa using (Real.tendsto_exp_atBot.comp hdiv).const_mul (1 / b)
    rw [Metric.tendsto_nhdsWithin_nhds] at htend
    obtain ⟨δ, hδ, h⟩ := htend ε hε
    refine ⟨δ, hδ, fun x hx hxd ↦ ?_⟩
    rcases eq_or_lt_of_le (show 0 ≤ x from hx) with rfl | hpos
    · simpa [H] using hε
    · simpa [H, not_le.mpr hpos] using h hpos hxd
  have htop : Tendsto H atTop (𝓝 (1 / b)) := by
    have h1 : Tendsto (fun t : ℝ ↦ (1 / b) * Real.exp (-b / t)) atTop (𝓝 (1 / b)) := by
      have hdiv : Tendsto (fun t : ℝ ↦ -b / t) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (-b)
      simpa using (Real.continuous_exp.continuousAt.tendsto.comp hdiv).const_mul (1 / b)
    refine h1.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht
    have ht0 : 0 < t := ht
    simp [H, not_le.mpr ht0]
  have hint : IntegrableOn (fun t : ℝ ↦ (1 / t ^ 2) * Real.exp (-b / t)) (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg hcont hderiv (fun t ht ↦ by positivity) htop
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htop
  simpa [H] using hval

lemma integrableOn_Ioi_inv_sq_exp {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ (1 / t ^ 2) * Real.exp (-b / t)) (Set.Ioi 0) := by
  by_contra h
  have h0 := integral_undef h
  rw [integral_Ioi_inv_sq_exp hb] at h0
  have hpos : 0 < 1 / b := by positivity
  linarith

end Schwinger

/-! ### Section 3: Master Fourier Identity and Upper Bound -/

section MasterAndUpper

noncomputable def mult (ξ : Space) : ℝ :=
  2 * Real.pi * (1 - 2 * (ξ 2) ^ 2 / ‖ξ‖ ^ 2)

lemma abs_mult_le (ξ : Space) : |mult ξ| ≤ 2 * Real.pi := by
  unfold mult
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  suffices h : |1 - 2 * (ξ 2) ^ 2 / ‖ξ‖ ^ 2| ≤ 1 by nlinarith [Real.pi_pos]
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · have hnz : 0 < ‖ξ‖ ^ 2 := by positivity
    have hle : (ξ 2) ^ 2 ≤ ‖ξ‖ ^ 2 := by
      rw [norm_sq_space]; nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
    have h0 : 0 ≤ (ξ 2) ^ 2 / ‖ξ‖ ^ 2 := by positivity
    have h1 : (ξ 2) ^ 2 / ‖ξ‖ ^ 2 ≤ 1 := (div_le_one hnz).mpr hle
    rw [abs_le, mul_div_assoc]
    constructor <;> linarith

lemma measurable_mult : Measurable mult := by
  unfold mult
  fun_prop

noncomputable def quadForm (f g : Space → ℂ) : ℝ :=
  (∫ ξ : Space, (mult ξ : ℂ) * star (𝓕 f ξ) * 𝓕 g ξ).re

lemma integrable_mult_mul_fourier {f g : Space → ℂ}
    (hf1 : Integrable f) (hf2 : MemLp f 2)
    (hg1 : Integrable g) (hg2 : MemLp g 2) :
    Integrable (fun ξ : Space ↦ (mult ξ : ℂ) * star (𝓕 f ξ) * 𝓕 g ξ) := by
  have hdom : Integrable (fun ξ : Space ↦ (2 * Real.pi) * (‖𝓕 f ξ‖ * ‖𝓕 g ξ‖)) :=
    (integrable_norm_mul_fourier hf1 hf2 hg1 hg2).const_mul _
  refine hdom.mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
  · have hm : AEStronglyMeasurable (fun ξ : Space ↦ (mult ξ : ℂ)) volume :=
      (Complex.continuous_ofReal.measurable.comp measurable_mult).aestronglyMeasurable
    have hF : AEStronglyMeasurable (𝓕 f) volume :=
      (continuous_fourier_of_integrable hf1).aestronglyMeasurable
    have hG : AEStronglyMeasurable (𝓕 g) volume :=
      (continuous_fourier_of_integrable hg1).aestronglyMeasurable
    exact (hm.mul hF.star).mul hG
  · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
    rw [mul_assoc]
    gcongr
    exact abs_mult_le ξ

lemma quadForm_le {f g : Space → ℂ}
    (hf1 : Integrable f) (hf2 : MemLp f 2)
    (hg1 : Integrable g) (hg2 : MemLp g 2) :
    |quadForm f g| ≤
      2 * Real.pi * Real.sqrt (∫ x : Space, ‖f x‖ ^ 2) * Real.sqrt (∫ x : Space, ‖g x‖ ^ 2) := by
  unfold quadForm
  calc
    |(∫ ξ : Space, (mult ξ : ℂ) * star (𝓕 f ξ) * 𝓕 g ξ).re|
      ≤ ‖∫ ξ : Space, (mult ξ : ℂ) * star (𝓕 f ξ) * 𝓕 g ξ‖ := Complex.abs_re_le_norm _
    _ ≤ ∫ ξ : Space, ‖(mult ξ : ℂ) * star (𝓕 f ξ) * 𝓕 g ξ‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ ξ : Space, (2 * Real.pi) * (‖𝓕 f ξ‖ * ‖𝓕 g ξ‖) := by
        apply integral_mono (integrable_mult_mul_fourier hf1 hf2 hg1 hg2).norm
          ((integrable_norm_mul_fourier hf1 hf2 hg1 hg2).const_mul _)
        intro ξ
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
        rw [mul_assoc]
        gcongr
        exact abs_mult_le ξ
    _ = 2 * Real.pi * ∫ ξ : Space, ‖𝓕 f ξ‖ * ‖𝓕 g ξ‖ := integral_const_mul _ _
    _ ≤ 2 * Real.pi * (Real.sqrt (∫ x : Space, ‖f x‖ ^ 2) * Real.sqrt (∫ x : Space, ‖g x‖ ^ 2)) := by
        gcongr
        exact integral_norm_mul_fourier_le hf1 hf2 hg1 hg2
    _ = 2 * Real.pi * Real.sqrt (∫ x : Space, ‖f x‖ ^ 2) * Real.sqrt (∫ x : Space, ‖g x‖ ^ 2) := by
        ring

lemma quadForm_sub_left {f₁ f₂ g : Space → ℂ}
    (hf₁1 : Integrable f₁) (hf₁2 : MemLp f₁ 2)
    (hf₂1 : Integrable f₂) (hf₂2 : MemLp f₂ 2)
    (hg1 : Integrable g) (hg2 : MemLp g 2) :
    quadForm (f₁ - f₂) g = quadForm f₁ g - quadForm f₂ g := by
  unfold quadForm
  have hF : ∀ ξ : Space, 𝓕 (f₁ - f₂) ξ = 𝓕 f₁ ξ - 𝓕 f₂ ξ := by
    intro ξ
    simp only [Real.fourier_eq, Pi.sub_apply, smul_sub]
    exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).mpr hf₁1)
      ((Real.fourierIntegral_convergent_iff ξ).mpr hf₂1)
  have heq : (fun ξ : Space ↦ (mult ξ : ℂ) * star (𝓕 (f₁ - f₂) ξ) * 𝓕 g ξ) =
      fun ξ : Space ↦ (mult ξ : ℂ) * star (𝓕 f₁ ξ) * 𝓕 g ξ -
        (mult ξ : ℂ) * star (𝓕 f₂ ξ) * 𝓕 g ξ := by
    ext ξ; rw [hF ξ, star_sub]; ring
  rw [heq, integral_sub (integrable_mult_mul_fourier hf₁1 hf₁2 hg1 hg2)
    (integrable_mult_mul_fourier hf₂1 hf₂2 hg1 hg2), Complex.sub_re]

lemma quadForm_sub_right {f g₁ g₂ : Space → ℂ}
    (hf1 : Integrable f) (hf2 : MemLp f 2)
    (hg₁1 : Integrable g₁) (hg₁2 : MemLp g₁ 2)
    (hg₂1 : Integrable g₂) (hg₂2 : MemLp g₂ 2) :
    quadForm f (g₁ - g₂) = quadForm f g₁ - quadForm f g₂ := by
  unfold quadForm
  have hG : ∀ ξ : Space, 𝓕 (g₁ - g₂) ξ = 𝓕 g₁ ξ - 𝓕 g₂ ξ := by
    intro ξ
    simp only [Real.fourier_eq, Pi.sub_apply, smul_sub]
    exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).mpr hg₁1)
      ((Real.fourierIntegral_convergent_iff ξ).mpr hg₂1)
  have heq : (fun ξ : Space ↦ (mult ξ : ℂ) * star (𝓕 f ξ) * 𝓕 (g₁ - g₂) ξ) =
      fun ξ : Space ↦ (mult ξ : ℂ) * star (𝓕 f ξ) * 𝓕 g₁ ξ -
        (mult ξ : ℂ) * star (𝓕 f ξ) * 𝓕 g₂ ξ := by
    ext ξ; rw [hG ξ]; ring
  rw [heq, integral_sub (integrable_mult_mul_fourier hf1 hf2 hg₁1 hg₁2)
    (integrable_mult_mul_fourier hf1 hf2 hg₂1 hg₂2), Complex.sub_re]

lemma quadForm_polarization {f g : Space → ℂ}
    (hf1 : Integrable f) (hf2 : MemLp f 2)
    (hg1 : Integrable g) (hg2 : MemLp g 2) :
    quadForm f g =
      (1 / 4 : ℝ) * ((∫ ξ : Space, mult ξ * ‖𝓕 (f + g) ξ‖ ^ 2) -
        (∫ ξ : Space, mult ξ * ‖𝓕 (f - g) ξ‖ ^ 2)) := by
  have hadd : ∀ ξ : Space, 𝓕 (f + g) ξ = 𝓕 f ξ + 𝓕 g ξ := by
    intro ξ
    simp only [Real.fourier_eq, Pi.add_apply, smul_add]
    exact integral_add ((Real.fourierIntegral_convergent_iff ξ).mpr hf1)
      ((Real.fourierIntegral_convergent_iff ξ).mpr hg1)
  have hsub : ∀ ξ : Space, 𝓕 (f - g) ξ = 𝓕 f ξ - 𝓕 g ξ := by
    intro ξ
    simp only [Real.fourier_eq, Pi.sub_apply, smul_sub]
    exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).mpr hf1)
      ((Real.fourierIntegral_convergent_iff ξ).mpr hg1)
  have hint_plus : Integrable (fun ξ : Space ↦ mult ξ * ‖𝓕 (f + g) ξ‖ ^ 2) := by
    have hdom : Integrable (fun ξ : Space ↦ (2 * Real.pi) * ‖𝓕 (f + g) ξ‖ ^ 2) :=
      (memLp_fourier (hf1.add hg1) (hf2.add hg2)).norm.integrable_sq.const_mul _
    refine hdom.mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
    · exact measurable_mult.aestronglyMeasurable.mul
        ((continuous_fourier_of_integrable (hf1.add hg1)).norm.pow 2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖𝓕 (f + g) ξ‖)]
      gcongr; exact abs_mult_le ξ
  have hint_minus : Integrable (fun ξ : Space ↦ mult ξ * ‖𝓕 (f - g) ξ‖ ^ 2) := by
    have hdom : Integrable (fun ξ : Space ↦ (2 * Real.pi) * ‖𝓕 (f - g) ξ‖ ^ 2) :=
      (memLp_fourier (hf1.sub hg1) (hf2.sub hg2)).norm.integrable_sq.const_mul _
    refine hdom.mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
    · exact measurable_mult.aestronglyMeasurable.mul
        ((continuous_fourier_of_integrable (hf1.sub hg1)).norm.pow 2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖𝓕 (f - g) ξ‖)]
      gcongr; exact abs_mult_le ξ
  unfold quadForm
  rw [← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (integrable_mult_mul_fourier hf1 hf2 hg1 hg2),
    ← integral_sub hint_plus hint_minus, ← integral_const_mul]
  congr 1; ext ξ
  rw [Complex.reCLM_apply, hadd ξ, hsub ξ]
  set a := 𝓕 f ξ
  set b := 𝓕 g ξ
  have hpol : ((mult ξ : ℂ) * star a * b).re =
      (1 / 4 : ℝ) * (mult ξ * ‖a + b‖ ^ 2 - mult ξ * ‖a - b‖ ^ 2) := by
    have h1 : ‖a + b‖ ^ 2 = (a.re + b.re) ^ 2 + (a.im + b.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    have h2 : ‖a - b‖ ^ 2 = (a.re - b.re) ^ 2 + (a.im - b.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    rw [h1, h2]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  exact hpol

lemma fourier_indicator_eq {S : Set Space} (hS : MeasurableSet S) (ξ : Space) :
    𝓕 (S.indicator fun _ ↦ (1 : ℂ)) ξ = ∫ x in S, (Real.fourierChar (-⟪x, ξ⟫_ℝ) : ℂ) := by
  rw [Real.fourier_eq, ← integral_indicator hS]
  congr 1; ext x
  by_cases hx : x ∈ S <;> simp [hx, Circle.smul_def]

lemma star_fourier_indicator_eq {S : Set Space} (hS : MeasurableSet S) (ξ : Space) :
    star (𝓕 (S.indicator fun _ ↦ (1 : ℂ)) ξ) = ∫ x in S, (Real.fourierChar ⟪x, ξ⟫_ℝ : ℂ) := by
  rw [fourier_indicator_eq hS ξ, Complex.star_def, ← integral_conj]
  congr 1; ext x
  rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, map_ofNat]

lemma continuous_gKernel : Continuous (fun q : ℝ × Space ↦ gKernel q.1 q.2) := by
  unfold gKernel
  have hrpow : Continuous (fun q : ℝ × Space ↦ q.1 ^ ((1 : ℝ) / 2)) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).comp continuous_fst
  have h1 : Continuous (fun q : ℝ × Space ↦ (2 / Real.sqrt Real.pi) * q.1 ^ ((1 : ℝ) / 2)) :=
    continuous_const.mul hrpow
  have h2 : Continuous (fun q : ℝ × Space ↦ 2 * q.1 * (q.2 2) ^ 2 - 1) := by fun_prop
  have h3 : Continuous (fun q : ℝ × Space ↦ Real.exp (-q.1 * ‖q.2‖ ^ 2)) := by fun_prop
  exact (h1.mul h2).mul h3

lemma integral_directionalKernel_eq_quadForm {A B : Set Space}
    (hAm : MeasurableSet A) (hBm : MeasurableSet B)
    (hAf : volume A < ∞) (hBf : volume B < ∞)
    {ε : ℝ} (hε : 0 < ε) (hsep : ∀ x ∈ A, ∀ y ∈ B, ε ≤ dist x y) :
    ∫ x in A, ∫ y in B, directionalKernel (x - y) e2 =
      quadForm (A.indicator fun _ ↦ (1 : ℂ)) (B.indicator fun _ ↦ (1 : ℂ)) := by
  let fA : Space → ℂ := A.indicator fun _ ↦ (1 : ℂ)
  let fB : Space → ℂ := B.indicator fun _ ↦ (1 : ℂ)
  have hfA1 : Integrable fA := (integrableOn_const hAf.ne).integrable_indicator hAm
  have hfB1 : Integrable fB := (integrableOn_const hBf.ne).integrable_indicator hBm
  have hfA2 : MemLp fA 2 := memLp_indicator_const 2 hAm 1 (Or.inr hAf.ne)
  have hfB2 : MemLp fB 2 := memLp_indicator_const 2 hBm 1 (Or.inr hBf.ne)
  have : IsFiniteMeasure (volume.restrict A) := ⟨by simp [hAf]⟩
  have : IsFiniteMeasure (volume.restrict B) := ⟨by simp [hBf]⟩
  let μAB : Measure (Space × Space) := (volume.restrict A).prod (volume.restrict B)
  have : IsFiniteMeasure μAB := Measure.prod.instIsFiniteMeasure _ _
  have hmemAB : ∀ᵐ p ∂μAB, p.1 ∈ A ∧ p.2 ∈ B := by
    have hprod : μAB (A ×ˢ B)ᶜ = 0 := by
      have : (A ×ˢ B)ᶜ = (Aᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ Bᶜ) := by ext ⟨x, y⟩; simp; tauto
      rw [this]
      refine measure_mono_null (Set.Subset.refl _) ?_
      refine measure_union_null ?_ ?_
      · simp [μAB, Measure.prod_prod, Measure.restrict_apply hAm.compl]
      · simp [μAB, Measure.prod_prod, Measure.restrict_apply hBm.compl]
    exact mem_ae_iff.mpr hprod
  have hcont_g : Continuous (fun q : (Space × Space) × ℝ ↦ gKernel q.2 (q.1.1 - q.1.2)) :=
    continuous_gKernel.comp (continuous_snd.prodMk (continuous_fst.fst.sub continuous_fst.snd))
  have hg_t_int : ∀ {t : ℝ}, 0 < t → Integrable (fun p : Space × Space ↦ gKernel t (p.1 - p.2)) μAB := by
    intro t ht0
    have hdom2 : Integrable (fun _ : Space × Space ↦
        (2 / Real.sqrt Real.pi) * t ^ ((1 : ℝ) / 2) * 3) μAB := integrable_const _
    refine hdom2.mono'
      (continuous_gKernel.comp (continuous_const.prodMk (continuous_fst.sub continuous_snd))).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    set z := p.1 - p.2
    have hz2 : (z 2) ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [norm_sq_space]; nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
    have hexp : t * ‖z‖ ^ 2 + 1 ≤ Real.exp (t * ‖z‖ ^ 2) := Real.add_one_le_exp _
    have hbound : |2 * t * (z 2) ^ 2 - 1| * Real.exp (-t * ‖z‖ ^ 2) ≤ 3 := by
      have h1 : |2 * t * (z 2) ^ 2 - 1| ≤ 2 * (t * ‖z‖ ^ 2) + 1 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (z 2), ht0]
      have h2 : (2 * (t * ‖z‖ ^ 2) + 1) * Real.exp (-t * ‖z‖ ^ 2) ≤ 3 := by
        rw [show -t * ‖z‖ ^ 2 = -(t * ‖z‖ ^ 2) by ring, Real.exp_neg,
          mul_inv_le_iff₀ (Real.exp_pos _)]
        nlinarith [mul_nonneg ht0.le (sq_nonneg ‖z‖)]
      nlinarith [mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-t * ‖z‖ ^ 2)).le]
    unfold gKernel
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 2 / Real.sqrt Real.pi),
      abs_of_nonneg (by positivity : 0 ≤ t ^ ((1 : ℝ) / 2)),
      abs_of_pos (Real.exp_pos _)]
    have hpos : 0 ≤ (2 / Real.sqrt Real.pi) * t ^ ((1 : ℝ) / 2) := by positivity
    calc
      2 / Real.sqrt Real.pi * t ^ ((1 : ℝ) / 2) * |2 * t * (z 2) ^ 2 - 1| *
          Real.exp (-t * ‖z‖ ^ 2)
        = (2 / Real.sqrt Real.pi * t ^ ((1 : ℝ) / 2)) *
          (|2 * t * (z 2) ^ 2 - 1| * Real.exp (-t * ‖z‖ ^ 2)) := by ring
      _ ≤ (2 / Real.sqrt Real.pi * t ^ ((1 : ℝ) / 2)) * 3 :=
          mul_le_mul_of_nonneg_left hbound hpos
  -- Step 1: Fubini swap between (A × B) and t ∈ Ioi 0
  have hg_joint : Integrable (fun q : (Space × Space) × ℝ ↦ gKernel q.2 (q.1.1 - q.1.2))
      (μAB.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff hcont_g.aestronglyMeasurable]
    constructor
    · filter_upwards [hmemAB] with p hp
      have hne : p.1 - p.2 ≠ 0 := by
        intro h0
        have hd : dist p.1 p.2 = 0 := dist_eq_zero.mpr (sub_eq_zero.mp h0)
        linarith [hsep p.1 hp.1 p.2 hp.2]
      exact integrableOn_gKernel hne
    · have hdom : Integrable (fun _ : Space × Space ↦ 4 / ε ^ 3) μAB := integrable_const _
      refine hdom.mono' hcont_g.aestronglyMeasurable.norm.integral_prod_right' ?_
      filter_upwards [hmemAB] with p hp
      have hd : ε ≤ ‖p.1 - p.2‖ := by simpa [dist_eq_norm] using hsep p.1 hp.1 p.2 hp.2
      have hne : p.1 - p.2 ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hd; linarith
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      refine (integral_Ioi_abs_gKernel_le hne).trans ?_
      gcongr
  have hStep1 : ∫ x in A, ∫ y in B, directionalKernel (x - y) e2 =
      ∫ t in Set.Ioi (0 : ℝ), ∫ x in A, ∫ y in B, gKernel t (x - y) := by
    have hK_int : Integrable (fun p : Space × Space ↦ directionalKernel (p.1 - p.2) e2) μAB := by
      have hdom : Integrable (fun _ : Space × Space ↦ 4 / ε ^ 3) μAB := integrable_const _
      refine hdom.mono' ?_ ?_
      · exact (Measurable.aestronglyMeasurable (by unfold directionalKernel; fun_prop))
      · filter_upwards [hmemAB] with p hp
        have hd : ε ≤ ‖p.1 - p.2‖ := by simpa [dist_eq_norm] using hsep p.1 hp.1 p.2 hp.2
        have hne : p.1 - p.2 ≠ 0 := by intro h0; rw [h0, norm_zero] at hd; linarith
        rw [← integral_Ioi_gKernel hne, Real.norm_eq_abs]
        refine (abs_integral_le_integral_abs).trans ?_
        exact (integral_Ioi_abs_gKernel_le hne).trans (by gcongr)
    calc
      ∫ x in A, ∫ y in B, directionalKernel (x - y) e2
        = ∫ p, directionalKernel (p.1 - p.2) e2 ∂μAB := (integral_prod _ hK_int).symm
      _ = ∫ p, (∫ t in Set.Ioi (0 : ℝ), gKernel t (p.1 - p.2)) ∂μAB := by
          apply integral_congr_ae
          filter_upwards [hmemAB] with p hp
          have hd : ε ≤ ‖p.1 - p.2‖ := by simpa [dist_eq_norm] using hsep p.1 hp.1 p.2 hp.2
          have hne : p.1 - p.2 ≠ 0 := by intro h0; rw [h0, norm_zero] at hd; linarith
          exact (integral_Ioi_gKernel hne).symm
      _ = ∫ t in Set.Ioi (0 : ℝ), ∫ p, gKernel t (p.1 - p.2) ∂μAB := integral_integral_swap hg_joint
      _ = ∫ t in Set.Ioi (0 : ℝ), ∫ x in A, ∫ y in B, gKernel t (x - y) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro t ht
          exact integral_prod _ (hg_t_int ht)
  -- Step 2: For fixed t > 0, express ∫_A ∫_B gKernel t (x - y) in Fourier space
  have hStep2 : ∀ t ∈ Set.Ioi (0 : ℝ),
      Complex.ofReal (∫ x in A, ∫ y in B, gKernel t (x - y)) =
        ∫ ξ : Space, wKernel t ξ * star (𝓕 fA ξ) * 𝓕 fB ξ := by
    intro t ht
    have ht0 : 0 < t := ht
    have hg_t := hg_t_int ht0
    have hFub_joint : Integrable
        (fun q : (Space × Space) × Space ↦ wKernel t q.2 * (Real.fourierChar ⟪q.1.1 - q.1.2, q.2⟫_ℝ : ℂ))
        (μAB.prod volume) := by
      have hdom : Integrable (fun q : (Space × Space) × Space ↦ (1 : ℝ) * ‖wKernel t q.2‖)
          (μAB.prod volume) := (integrable_const (1 : ℝ)).mul_prod (integrable_wKernel ht0).norm
      refine hdom.mono' ?_ (ae_of_all _ fun q ↦ ?_)
      · exact Continuous.aestronglyMeasurable (by unfold wKernel; fun_prop)
      · simp [Circle.norm_coe]
    calc
      Complex.ofReal (∫ x in A, ∫ y in B, gKernel t (x - y))
        = Complex.ofReal (∫ p, gKernel t (p.1 - p.2) ∂μAB) := by rw [integral_prod _ hg_t]
      _ = ∫ p, (gKernel t (p.1 - p.2) : ℂ) ∂μAB :=
          (Complex.ofRealCLM.integral_comp_comm hg_t).symm
      _ = ∫ p, (∫ ξ : Space, wKernel t ξ * (Real.fourierChar ⟪p.1 - p.2, ξ⟫_ℝ : ℂ)) ∂μAB := by
          congr 1; ext p; exact gKernel_eq_fourier_integral ht0 (p.1 - p.2)
      _ = ∫ ξ : Space, ∫ p, wKernel t ξ * (Real.fourierChar ⟪p.1 - p.2, ξ⟫_ℝ : ℂ) ∂μAB :=
          integral_integral_swap hFub_joint
      _ = ∫ ξ : Space, wKernel t ξ * star (𝓕 fA ξ) * 𝓕 fB ξ := by
          congr 1; ext ξ
          rw [integral_const_mul, mul_assoc]
          congr 1
          let c1 : Space → ℂ := fun x ↦ (Real.fourierChar ⟪x, ξ⟫_ℝ : ℂ)
          let c2 : Space → ℂ := fun y ↦ (Real.fourierChar (-⟪y, ξ⟫_ℝ) : ℂ)
          have hsep_char : (fun p : Space × Space ↦ (Real.fourierChar ⟪p.1 - p.2, ξ⟫_ℝ : ℂ)) =
              fun p ↦ c1 p.1 * c2 p.2 := by
            ext p
            simp only [c1, c2]
            rw [inner_sub_left, sub_eq_add_neg, AddChar.map_add_eq_mul, Circle.coe_mul]
          rw [hsep_char, integral_prod_mul (f := c1) (g := c2),
            star_fourier_indicator_eq hAm ξ, fourier_indicator_eq hBm ξ]
  -- Step 3: Swap t ∈ Ioi 0 and ξ : Space
  have hStep3_meas : AEStronglyMeasurable
      (fun q : ℝ × Space ↦ wKernel q.1 q.2 * star (𝓕 fA q.2) * 𝓕 fB q.2)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
    have h1 : Measurable (fun q : ℝ × Space ↦ wKernel q.1 q.2) := by
      unfold wKernel; fun_prop
    have h2 : Measurable (fun q : ℝ × Space ↦ star (𝓕 fA q.2)) :=
      (continuous_fourier_of_integrable hfA1).star.measurable.comp measurable_snd
    have h3 : Measurable (fun q : ℝ × Space ↦ 𝓕 fB q.2) :=
      (continuous_fourier_of_integrable hfB1).measurable.comp measurable_snd
    exact ((h1.mul h2).mul h3).aestronglyMeasurable
  have hStep3_joint : Integrable
      (fun q : ℝ × Space ↦ wKernel q.1 q.2 * star (𝓕 fA q.2) * 𝓕 fB q.2)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
    rw [integrable_prod_iff' hStep3_meas]
    constructor
    · have hne0 : ∀ᵐ ξ : Space ∂volume, ξ ≠ 0 := by
        rw [ae_iff]; simp
      filter_upwards [hne0] with ξ hξ
      have hb : 0 < Real.pi ^ 2 * ‖ξ‖ ^ 2 := by positivity
      have hdom : IntegrableOn (fun t : ℝ ↦
          (4 * Real.pi ^ 3 * (ξ 2) ^ 2 * ‖𝓕 fA ξ‖ * ‖𝓕 fB ξ‖) *
            ((1 / t ^ 2) * Real.exp (-(Real.pi ^ 2 * ‖ξ‖ ^ 2) / t))) (Set.Ioi 0) :=
        (integrableOn_Ioi_inv_sq_exp hb).const_mul _
      refine hdom.mono' ?_ ?_
      · exact (Measurable.aestronglyMeasurable (by unfold wKernel; fun_prop))
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := ht
        unfold wKernel
        simp only [norm_mul, norm_div, norm_neg, norm_pow, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_eq_abs, norm_star, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re,
          abs_of_pos Real.pi_pos, abs_of_pos ht0, sq_abs]
        have heq_exp : Real.exp (-(Real.pi ^ 2 * ‖ξ‖ ^ 2 / t)) =
            Real.exp (-(Real.pi ^ 2 * ‖ξ‖ ^ 2) / t) := by congr 1; ring
        rw [heq_exp]
        exact le_of_eq (by ring)
    · have hdom : Integrable (fun ξ : Space ↦ (4 * Real.pi) * (‖𝓕 fA ξ‖ * ‖𝓕 fB ξ‖)) :=
        (integrable_norm_mul_fourier hfA1 hfA2 hfB1 hfB2).const_mul _
      have hStep3_sm : StronglyMeasurable
          (fun q : ℝ × Space ↦ ‖wKernel q.1 q.2 * star (𝓕 fA q.2) * 𝓕 fB q.2‖) := by
        have h1 : Measurable (fun q : ℝ × Space ↦ wKernel q.1 q.2) := by
          unfold wKernel; fun_prop
        have h2 : Measurable (fun q : ℝ × Space ↦ star (𝓕 fA q.2)) :=
          (continuous_fourier_of_integrable hfA1).star.measurable.comp measurable_snd
        have h3 : Measurable (fun q : ℝ × Space ↦ 𝓕 fB q.2) :=
          (continuous_fourier_of_integrable hfB1).measurable.comp measurable_snd
        exact (((h1.mul h2).mul h3).norm).stronglyMeasurable
      refine hdom.mono' hStep3_sm.integral_prod_left.aestronglyMeasurable ?_
      have hne0 : ∀ᵐ ξ : Space ∂volume, ξ ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hne0] with ξ hξ
      have hb : 0 < Real.pi ^ 2 * ‖ξ‖ ^ 2 := by positivity
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hcalc : ∫ t in Set.Ioi (0 : ℝ), ‖wKernel t ξ * star (𝓕 fA ξ) * 𝓕 fB ξ‖ =
          (4 * Real.pi * ((ξ 2) ^ 2 / ‖ξ‖ ^ 2)) * (‖𝓕 fA ξ‖ * ‖𝓕 fB ξ‖) := by
        have hcongr : ∫ t in Set.Ioi (0 : ℝ), ‖wKernel t ξ * star (𝓕 fA ξ) * 𝓕 fB ξ‖ =
            ∫ t in Set.Ioi (0 : ℝ),
              (4 * Real.pi ^ 3 * (ξ 2) ^ 2 * ‖𝓕 fA ξ‖ * ‖𝓕 fB ξ‖) *
                ((1 / t ^ 2) * Real.exp (-(Real.pi ^ 2 * ‖ξ‖ ^ 2) / t)) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro t ht
          have ht0 : 0 < t := ht
          unfold wKernel
          simp only [norm_mul, norm_div, norm_neg, norm_pow, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_eq_abs, norm_star, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re,
            abs_of_pos Real.pi_pos, abs_of_pos ht0, sq_abs]
          have heq_exp : Real.exp (-(Real.pi ^ 2 * ‖ξ‖ ^ 2 / t)) =
              Real.exp (-(Real.pi ^ 2 * ‖ξ‖ ^ 2) / t) := by congr 1; ring
          rw [heq_exp]; ring
        rw [hcongr, integral_const_mul, integral_Ioi_inv_sq_exp hb]
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have hnz : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
        field_simp
      rw [hcalc]
      have hle : (ξ 2) ^ 2 / ‖ξ‖ ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity : 0 < ‖ξ‖ ^ 2), norm_sq_space]
        nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
      calc
        4 * Real.pi * ((ξ 2) ^ 2 / ‖ξ‖ ^ 2) * (‖𝓕 fA ξ‖ * ‖𝓕 fB ξ‖)
          ≤ (4 * Real.pi * 1) * (‖𝓕 fA ξ‖ * ‖𝓕 fB ξ‖) := by gcongr
        _ = 4 * Real.pi * (‖𝓕 fA ξ‖ * ‖𝓕 fB ξ‖) := by ring
  -- Compute the complex value via Steps 1, 2, 3
  have hComplex : Complex.ofReal (∫ x in A, ∫ y in B, directionalKernel (x - y) e2) =
      ∫ ξ : Space, ((-4 * Real.pi * ((ξ 2) ^ 2 / ‖ξ‖ ^ 2) : ℝ) : ℂ) *
        star (𝓕 fA ξ) * 𝓕 fB ξ := by
    have hgt_int : IntegrableOn (fun t : ℝ ↦ ∫ x in A, ∫ y in B, gKernel t (x - y)) (Set.Ioi 0) := by
      have h := hg_joint.integral_prod_right
      refine h.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
      exact integral_prod _ (hg_t_int ht)
    calc
      Complex.ofReal (∫ x in A, ∫ y in B, directionalKernel (x - y) e2)
        = Complex.ofReal (∫ t in Set.Ioi (0 : ℝ), ∫ x in A, ∫ y in B, gKernel t (x - y)) := by
          rw [hStep1]
      _ = ∫ t in Set.Ioi (0 : ℝ), Complex.ofReal (∫ x in A, ∫ y in B, gKernel t (x - y)) :=
          (Complex.ofRealCLM.integral_comp_comm hgt_int).symm
      _ = ∫ t in Set.Ioi (0 : ℝ), ∫ ξ : Space, wKernel t ξ * star (𝓕 fA ξ) * 𝓕 fB ξ :=
          setIntegral_congr_fun measurableSet_Ioi hStep2
      _ = ∫ ξ : Space, ∫ t in Set.Ioi (0 : ℝ), wKernel t ξ * star (𝓕 fA ξ) * 𝓕 fB ξ :=
          integral_integral_swap hStep3_joint
      _ = ∫ ξ : Space, ((-4 * Real.pi * ((ξ 2) ^ 2 / ‖ξ‖ ^ 2) : ℝ) : ℂ) *
            star (𝓕 fA ξ) * 𝓕 fB ξ := by
          apply integral_congr_ae
          have hne0 : ∀ᵐ ξ : Space ∂volume, ξ ≠ 0 := by rw [ae_iff]; simp
          filter_upwards [hne0] with ξ hξ
          have hb : 0 < Real.pi ^ 2 * ‖ξ‖ ^ 2 := by positivity
          have hfactor : ∀ t ∈ Set.Ioi (0 : ℝ),
              wKernel t ξ * star (𝓕 fA ξ) * 𝓕 fB ξ =
                ((-4 * (Real.pi : ℂ) ^ 3 * (ξ 2 : ℂ) ^ 2) * (star (𝓕 fA ξ) * 𝓕 fB ξ)) *
                  Complex.ofReal ((1 / t ^ 2) * Real.exp (-(Real.pi ^ 2 * ‖ξ‖ ^ 2) / t)) := by
            intro t _
            unfold wKernel
            push_cast
            have hexp : Complex.exp (-((Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / (t : ℂ))) =
                Complex.exp (-((Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2) / (t : ℂ)) := by
              congr 1; ring
            rw [hexp]; ring
          rw [setIntegral_congr_fun measurableSet_Ioi hfactor, integral_const_mul,
            show (∫ t in Set.Ioi (0 : ℝ),
                Complex.ofReal ((1 / t ^ 2) * Real.exp (-(Real.pi ^ 2 * ‖ξ‖ ^ 2) / t))) =
              Complex.ofReal (∫ t in Set.Ioi (0 : ℝ),
                (1 / t ^ 2) * Real.exp (-(Real.pi ^ 2 * ‖ξ‖ ^ 2) / t)) from
              Complex.ofRealCLM.integral_comp_comm (integrableOn_Ioi_inv_sq_exp hb),
            integral_Ioi_inv_sq_exp hb]
          have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          have hnz : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ)
          push_cast
          field_simp
  -- Step 4: Add 2π * ⟨𝓕 fA, 𝓕 fB⟩ = 2π * ⟨fA, fB⟩ = 0 (disjointness)
  have hdisj : ∫ ξ : Space, star (𝓕 fA ξ) * 𝓕 fB ξ = 0 := by
    rw [integral_star_mul_fourier hfA1 hfA2 hfB1 hfB2]
    have hzero : (fun x : Space ↦ star (fA x) * fB x) = fun _ ↦ (0 : ℂ) := by
      ext x
      by_cases hxA : x ∈ A
      · have hxB : x ∉ B := by
          intro hxB
          have := hsep x hxA x hxB
          simp at this
          linarith
        simp [fA, fB, hxA, hxB]
      · simp [fA, fB, hxA]
    rw [hzero, integral_zero]
  have hint_disj : Integrable (fun ξ : Space ↦ ((2 * Real.pi : ℝ) : ℂ) * (star (𝓕 fA ξ) * 𝓕 fB ξ)) :=
    ((memLp_fourier hfA1 hfA2).star.integrable_mul (memLp_fourier hfB1 hfB2)).const_mul _
  have hint_k : Integrable (fun ξ : Space ↦
      ((-4 * Real.pi * ((ξ 2) ^ 2 / ‖ξ‖ ^ 2) : ℝ) : ℂ) * star (𝓕 fA ξ) * 𝓕 fB ξ) := by
    have hdom : Integrable (fun ξ : Space ↦ (4 * Real.pi) * (‖𝓕 fA ξ‖ * ‖𝓕 fB ξ‖)) :=
      (integrable_norm_mul_fourier hfA1 hfA2 hfB1 hfB2).const_mul _
    refine hdom.mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
    · have h1 : Measurable (fun ξ : Space ↦ ((-4 * Real.pi * ((ξ 2) ^ 2 / ‖ξ‖ ^ 2) : ℝ) : ℂ)) := by
        fun_prop
      exact (h1.aestronglyMeasurable.mul
        (continuous_fourier_of_integrable hfA1).star.aestronglyMeasurable).mul
        (continuous_fourier_of_integrable hfB1).aestronglyMeasurable
    · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      by_cases hξ : ξ = 0
      · subst hξ; simp [Real.pi_pos.le]
      · rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
          abs_of_pos Real.pi_pos,
          abs_of_nonneg (by positivity : 0 ≤ (ξ 2) ^ 2 / ‖ξ‖ ^ 2)]
        have hle : (ξ 2) ^ 2 / ‖ξ‖ ^ 2 ≤ 1 := by
          rw [div_le_one (by positivity : 0 < ‖ξ‖ ^ 2), norm_sq_space]
          nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
        nlinarith [Real.pi_pos]
  have hComplex2 : Complex.ofReal (∫ x in A, ∫ y in B, directionalKernel (x - y) e2) =
      ∫ ξ : Space, (mult ξ : ℂ) * star (𝓕 fA ξ) * 𝓕 fB ξ := by
    calc
      Complex.ofReal (∫ x in A, ∫ y in B, directionalKernel (x - y) e2)
        = (∫ ξ : Space, ((-4 * Real.pi * ((ξ 2) ^ 2 / ‖ξ‖ ^ 2) : ℝ) : ℂ) *
            star (𝓕 fA ξ) * 𝓕 fB ξ) +
          ((2 * Real.pi : ℝ) : ℂ) * (∫ ξ : Space, star (𝓕 fA ξ) * 𝓕 fB ξ) := by
          rw [hComplex, hdisj, mul_zero, add_zero]
      _ = (∫ ξ : Space, ((-4 * Real.pi * ((ξ 2) ^ 2 / ‖ξ‖ ^ 2) : ℝ) : ℂ) *
            star (𝓕 fA ξ) * 𝓕 fB ξ) +
          (∫ ξ : Space, ((2 * Real.pi : ℝ) : ℂ) * (star (𝓕 fA ξ) * 𝓕 fB ξ)) := by
          rw [integral_const_mul]
      _ = ∫ ξ : Space, (((-4 * Real.pi * ((ξ 2) ^ 2 / ‖ξ‖ ^ 2) : ℝ) : ℂ) *
            star (𝓕 fA ξ) * 𝓕 fB ξ +
            ((2 * Real.pi : ℝ) : ℂ) * (star (𝓕 fA ξ) * 𝓕 fB ξ)) :=
          (integral_add hint_k hint_disj).symm
      _ = ∫ ξ : Space, (mult ξ : ℂ) * star (𝓕 fA ξ) * 𝓕 fB ξ := by
          congr 1; ext ξ; unfold mult; push_cast; ring
  have hre := congr_arg Complex.re hComplex2
  simpa [quadForm, fA, fB] using hre

lemma exists_isometry_to_e2 {v : Space} (hv : ‖v‖ = 1) :
    ∃ U : Space ≃ₗᵢ[ℝ] Space, U v = e2 := by
  by_cases hve : v = e2
  · exact ⟨LinearIsometryEquiv.refl ℝ Space, hve⟩
  · let w : Space := v - e2
    have hw : w ≠ 0 := sub_ne_zero.mpr hve
    have hwn : ‖w‖ ^ 2 ≠ 0 := by positivity
    let f : Space →ₗ[ℝ] Space :=
      LinearMap.id - ((2 / ‖w‖ ^ 2) • (innerSL ℝ w).toLinearMap).smulRight w
    have hf_apply : ∀ x : Space, f x = x - (2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2) • w := by
      intro x
      simp only [f, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
        LinearMap.smul_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply, smul_eq_mul]
      congr 2
      ring
    have hinv : ∀ x : Space, f (f x) = x := by
      intro x
      rw [hf_apply, hf_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have : 2 * (⟪w, x⟫_ℝ - 2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 =
          -(2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2) := by
        field_simp [hwn]; ring
      rw [this, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hnorm : ∀ x : Space, ‖f x‖ = ‖x‖ := by
      intro x
      have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [hf_apply, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          inner_smul_right, real_inner_comm x w]
        field_simp [hwn]
        ring
      nlinarith [norm_nonneg (f x), norm_nonneg x]
    let e : Space ≃ₗ[ℝ] Space := LinearEquiv.ofLinearMap f f (LinearMap.ext hinv) (LinearMap.ext hinv)
    let U : Space ≃ₗᵢ[ℝ] Space := { e with norm_map' := hnorm }
    refine ⟨U, ?_⟩
    change f v = e2
    rw [hf_apply]
    have h1 : ‖w‖ ^ 2 = 2 * (1 - ⟪v, e2⟫_ℝ) := by
      simp only [w]
      rw [norm_sub_sq_real, hv, norm_e2]
      ring
    have h2 : ⟪w, v⟫_ℝ = 1 - ⟪v, e2⟫_ℝ := by
      simp only [w]
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hv, real_inner_comm e2 v]
      ring
    have hcoef : 2 * ⟪w, v⟫_ℝ / ‖w‖ ^ 2 = 1 := by
      rw [h1, h2]
      have hne : 1 - ⟪v, e2⟫_ℝ ≠ 0 := by
        intro h0; apply hwn; rw [h1, h0]; ring
      field_simp [hne]
    rw [hcoef, one_smul]
    simp [w]

lemma upper_bound_e2 {A B : Set Space} (hAB : Admissible A B) :
    |averagedHessian A B e2| ≤ 2 * Real.pi := by
  rcases hAB with ⟨hAo, hBo, _, _, hApos, hAfin, hAeqB, ε, hε, hsep⟩
  have hBfin : volume B < ∞ := hAeqB ▸ hAfin
  unfold averagedHessian
  rw [integral_directionalKernel_eq_quadForm hAo.measurableSet hBo.measurableSet hAfin hBfin hε hsep]
  have hvol_pos : 0 < (volume A).toReal := ENNReal.toReal_pos hApos.ne' hAfin.ne
  rw [abs_div, abs_of_pos hvol_pos, div_le_iff₀ hvol_pos]
  let fA : Space → ℂ := A.indicator fun _ ↦ (1 : ℂ)
  let fB : Space → ℂ := B.indicator fun _ ↦ (1 : ℂ)
  have hfA1 : Integrable fA := (integrableOn_const hAfin.ne).integrable_indicator hAo.measurableSet
  have hfB1 : Integrable fB := (integrableOn_const hBfin.ne).integrable_indicator hBo.measurableSet
  have hfA2 : MemLp fA 2 := memLp_indicator_const 2 hAo.measurableSet 1 (Or.inr hAfin.ne)
  have hfB2 : MemLp fB 2 := memLp_indicator_const 2 hBo.measurableSet 1 (Or.inr hBfin.ne)
  have hL2A : ∫ x : Space, ‖fA x‖ ^ 2 = (volume A).toReal := by
    have : (fun x : Space ↦ ‖fA x‖ ^ 2) = A.indicator fun _ ↦ (1 : ℝ) := by
      ext x; by_cases hx : x ∈ A <;> simp [fA, hx]
    rw [this, integral_indicator_const _ hAo.measurableSet, smul_eq_mul, mul_one]
    rfl
  have hL2B : ∫ x : Space, ‖fB x‖ ^ 2 = (volume B).toReal := by
    have : (fun x : Space ↦ ‖fB x‖ ^ 2) = B.indicator fun _ ↦ (1 : ℝ) := by
      ext x; by_cases hx : x ∈ B <;> simp [fB, hx]
    rw [this, integral_indicator_const _ hBo.measurableSet, smul_eq_mul, mul_one]
    rfl
  calc
    |quadForm fA fB|
      ≤ 2 * Real.pi * Real.sqrt (∫ x : Space, ‖fA x‖ ^ 2) * Real.sqrt (∫ x : Space, ‖fB x‖ ^ 2) :=
        quadForm_le hfA1 hfA2 hfB1 hfB2
    _ = 2 * Real.pi * (Real.sqrt (volume A).toReal * Real.sqrt (volume A).toReal) := by
        rw [hL2A, hL2B, hAeqB]; ring
    _ = 2 * Real.pi * (volume A).toReal := by
        rw [Real.mul_self_sqrt hvol_pos.le]

lemma upper_bound : ∀ k ∈ formFactors, k ≤ 2 * Real.pi := by
  rintro k ⟨A, B, hAB, v, hv, rfl⟩
  obtain ⟨U, hUv⟩ := exists_isometry_to_e2 hv
  have hmp : MeasurePreserving U volume volume := U.measurePreserving
  have hmp_symm : MeasurePreserving U.symm volume volume := U.symm.measurePreserving
  have hUA : volume (U '' A) = volume A := by
    rw [Set.image_eq_preimage_of_inverse U.symm_apply_apply U.apply_symm_apply]
    exact hmp_symm.measure_preimage_emb U.symm.toHomeomorph.measurableEmbedding _
  have hUB : volume (U '' B) = volume B := by
    rw [Set.image_eq_preimage_of_inverse U.symm_apply_apply U.apply_symm_apply]
    exact hmp_symm.measure_preimage_emb U.symm.toHomeomorph.measurableEmbedding _
  have hAB' : Admissible (U '' A) (U '' B) := by
    rcases hAB with ⟨hAo, hBo, hAc, hBc, hApos, hAfin, hAeqB, ε, hε, hsep⟩
    refine ⟨U.toHomeomorph.isOpenMap A hAo, U.toHomeomorph.isOpenMap B hBo,
      hAc.image U U.continuous.continuousOn, hBc.image U U.continuous.continuousOn,
      hUA.symm ▸ hApos, hUA.symm ▸ hAfin, by rw [hUA, hUB, hAeqB], ε, hε, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [U.isometry.dist_eq]
    exact hsep x hx y hy
  have heq : averagedHessian A B v = averagedHessian (U '' A) (U '' B) e2 := by
    unfold averagedHessian
    rw [hUA]
    congr 1
    have hinner : ∀ x : Space,
        ∫ y in U '' B, directionalKernel (U x - y) e2 =
          ∫ y in B, directionalKernel (x - y) v := by
      intro x
      rw [hmp.setIntegral_image_emb U.toHomeomorph.measurableEmbedding]
      congr 1; ext y
      unfold directionalKernel
      rw [← hUv, ← map_sub, U.inner_map_map, U.norm_map, U.norm_map]
    rw [hmp.setIntegral_image_emb U.toHomeomorph.measurableEmbedding]
    congr 1; ext x
    exact (hinner x).symm
  rw [heq]
  exact upper_bound_e2 hAB'

end MasterAndUpper

/-! ### Section 4: Lower Bound via Interleaved Slabs and Connected Approximation -/

section LowerBound

/-! #### 4A: 3D boxes and product integrals -/

def box3 (S₀ S₁ S₂ : Set ℝ) : Set Space :=
  {x : Space | x 0 ∈ S₀ ∧ x 1 ∈ S₁ ∧ x 2 ∈ S₂}

lemma measurableSet_box3 {S₀ S₁ S₂ : Set ℝ}
    (h0 : MeasurableSet S₀) (h1 : MeasurableSet S₁) (h2 : MeasurableSet S₂) :
    MeasurableSet (box3 S₀ S₁ S₂) := by
  unfold box3
  have m0 : Measurable (fun x : Space ↦ x 0) := (EuclideanSpace.proj (0 : Fin 3)).continuous.measurable
  have m1 : Measurable (fun x : Space ↦ x 1) := (EuclideanSpace.proj (1 : Fin 3)).continuous.measurable
  have m2 : Measurable (fun x : Space ↦ x 2) := (EuclideanSpace.proj (2 : Fin 3)).continuous.measurable
  exact (h0.preimage m0).inter ((h1.preimage m1).inter (h2.preimage m2))

lemma isOpen_box3 {S₀ S₁ S₂ : Set ℝ}
    (h0 : IsOpen S₀) (h1 : IsOpen S₁) (h2 : IsOpen S₂) :
    IsOpen (box3 S₀ S₁ S₂) := by
  unfold box3
  have c0 : Continuous (fun x : Space ↦ x 0) := (EuclideanSpace.proj (0 : Fin 3)).continuous
  have c1 : Continuous (fun x : Space ↦ x 1) := (EuclideanSpace.proj (1 : Fin 3)).continuous
  have c2 : Continuous (fun x : Space ↦ x 2) := (EuclideanSpace.proj (2 : Fin 3)).continuous
  exact (h0.preimage c0).inter ((h1.preimage c1).inter (h2.preimage c2))

lemma convex_box3_Ioo (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ) :
    Convex ℝ (box3 (Set.Ioo a₀ b₀) (Set.Ioo a₁ b₁) (Set.Ioo a₂ b₂)) := by
  intro x hx y hy s t hs ht hst
  refine ⟨?_, ?_, ?_⟩
  · simpa [PiLp.add_apply, PiLp.smul_apply] using convex_Ioo a₀ b₀ hx.1 hy.1 hs ht hst
  · simpa [PiLp.add_apply, PiLp.smul_apply] using convex_Ioo a₁ b₁ hx.2.1 hy.2.1 hs ht hst
  · simpa [PiLp.add_apply, PiLp.smul_apply] using convex_Ioo a₂ b₂ hx.2.2 hy.2.2 hs ht hst

lemma volume_box3 (S₀ S₁ S₂ : Set ℝ) :
    volume (box3 S₀ S₁ S₂) = volume S₀ * volume S₁ * volume S₂ := by
  have hpre : (WithLp.toLp 2 : (Fin 3 → ℝ) → Space) ⁻¹' box3 S₀ S₁ S₂ =
      Set.univ.pi ![S₀, S₁, S₂] := by
    ext v
    simp only [Set.mem_preimage, box3, Set.mem_univ_pi]
    constructor
    · rintro ⟨h0, h1, h2⟩ i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    · intro h
      exact ⟨h 0, h 1, h 2⟩
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding, hpre]
  change (Measure.pi fun _ : Fin 3 ↦ (volume : Measure ℝ)) (Set.univ.pi ![S₀, S₁, S₂]) = _
  rw [Measure.pi_pi]
  simp [Fin.prod_univ_three, mul_assoc]

lemma volume_box3_Ioo {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ}
    (h0 : a₀ ≤ b₀) (h1 : a₁ ≤ b₁) :
    volume (box3 (Set.Ioo a₀ b₀) (Set.Ioo a₁ b₁) (Set.Ioo a₂ b₂)) =
      ENNReal.ofReal ((b₀ - a₀) * (b₁ - a₁) * (b₂ - a₂)) := by
  rw [volume_box3, Real.volume_Ioo, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr h0),
    ← ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h1))]

noncomputable def prod3 (f₀ f₁ f₂ : ℝ → ℂ) : Space → ℂ :=
  fun x ↦ f₀ (x 0) * f₁ (x 1) * f₂ (x 2)

lemma fourier_prod3 {f₀ f₁ f₂ : ℝ → ℂ} (ξ : Space) :
    𝓕 (prod3 f₀ f₁ f₂) ξ = 𝓕 f₀ (ξ 0) * 𝓕 f₁ (ξ 1) * 𝓕 f₂ (ξ 2) := by
  rw [Real.fourier_eq, ← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  let g : Fin 3 → ℝ → ℂ := fun i u ↦
    if i = 0 then Complex.exp (↑(2 * Real.pi * (-u * ξ 0)) * I) * f₀ u
    else if i = 1 then Complex.exp (↑(2 * Real.pi * (-u * ξ 1)) * I) * f₁ u
    else Complex.exp (↑(2 * Real.pi * (-u * ξ 2)) * I) * f₂ u
  have heq : (fun v : Fin 3 → ℝ ↦
      Real.fourierChar (-⟪WithLp.toLp 2 v, ξ⟫_ℝ) • prod3 f₀ f₁ f₂ (WithLp.toLp 2 v)) =
      fun v ↦ ∏ i : Fin 3, g i (v i) := by
    ext v
    simp only [Fin.prod_univ_three, g, prod3, Circle.smul_def, Real.fourierChar_apply, Fin.isValue]
    simp only [show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
    have hinner : -⟪WithLp.toLp 2 v, ξ⟫_ℝ = (-v 0 * ξ 0) + (-v 1 * ξ 1) + (-v 2 * ξ 2) := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    change Complex.exp (↑(2 * Real.pi * -⟪WithLp.toLp 2 v, ξ⟫_ℝ) * I) *
        (f₀ (v 0) * f₁ (v 1) * f₂ (v 2)) = _
    rw [hinner]
    have hexp : Complex.exp (↑(2 * Real.pi * (-v 0 * ξ 0 + -v 1 * ξ 1 + -v 2 * ξ 2)) * I) =
        Complex.exp (↑(2 * Real.pi * (-v 0 * ξ 0)) * I) *
        Complex.exp (↑(2 * Real.pi * (-v 1 * ξ 1)) * I) *
        Complex.exp (↑(2 * Real.pi * (-v 2 * ξ 2)) * I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hexp]; ring
  rw [heq, integral_fintype_prod_volume_eq_prod]
  simp only [Fin.prod_univ_three, g, Real.fourier_eq, Fin.isValue]
  simp only [show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
  congr 1
  · congr 1
    · congr 1; ext u
      simp [Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply, mul_comm]
    · congr 1; ext u
      simp [Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply, mul_comm]
  · congr 1; ext u
    simp [Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply, mul_comm]

lemma integral_prod3_real (g₀ g₁ g₂ : ℝ → ℝ) :
    ∫ ξ : Space, g₀ (ξ 0) * g₁ (ξ 1) * g₂ (ξ 2) =
      (∫ u : ℝ, g₀ u) * (∫ u : ℝ, g₁ u) * (∫ u : ℝ, g₂ u) := by
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  let g : Fin 3 → ℝ → ℝ := fun i u ↦ if i = 0 then g₀ u else if i = 1 then g₁ u else g₂ u
  have heq : (fun v : Fin 3 → ℝ ↦
      g₀ ((WithLp.toLp 2 v : Space) 0) * g₁ ((WithLp.toLp 2 v : Space) 1) *
        g₂ ((WithLp.toLp 2 v : Space) 2)) = fun v ↦ ∏ i : Fin 3, g i (v i) := by
    ext v
    simp only [Fin.prod_univ_three, g, Fin.isValue,
      show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
  rw [heq, integral_fintype_prod_volume_eq_prod]
  simp [Fin.prod_univ_three, g]

lemma integrable_prod3_real {g₀ g₁ g₂ : ℝ → ℝ}
    (h0 : Integrable g₀) (h1 : Integrable g₁) (h2 : Integrable g₂) :
    Integrable (fun ξ : Space ↦ g₀ (ξ 0) * g₁ (ξ 1) * g₂ (ξ 2)) := by
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  let g : Fin 3 → ℝ → ℝ := fun i u ↦ if i = 0 then g₀ u else if i = 1 then g₁ u else g₂ u
  have hg : ∀ i : Fin 3, Integrable (g i) := by
    intro i; fin_cases i <;> simpa [g]
  have hprod := Integrable.fintype_prod hg
  refine hprod.congr (ae_of_all _ fun v ↦ ?_)
  simp only [Function.comp_def, Fin.prod_univ_three, g, Fin.isValue,
    show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]

/-! #### 4B: 1D Fourier bounds for intervals and square waves -/

noncomputable def indIoo (a : ℝ) : ℝ → ℂ :=
  (Set.Ioo 0 a).indicator fun _ ↦ (1 : ℂ)

lemma integrable_indIoo (a : ℝ) : Integrable (indIoo a) :=
  (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).integrable_indicator
    measurableSet_Ioo

lemma memLp_indIoo (a : ℝ) : MemLp (indIoo a) 2 :=
  memLp_indicator_const 2 measurableSet_Ioo 1
    (Or.inr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))

lemma integral_norm_sq_indIoo {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, ‖indIoo a x‖ ^ 2 = a := by
  have h : (fun x : ℝ ↦ ‖indIoo a x‖ ^ 2) = (Set.Ioo 0 a).indicator fun _ ↦ (1 : ℝ) := by
    ext x; by_cases hx : x ∈ Set.Ioo 0 a <;> simp [indIoo, hx]
  rw [h, integral_indicator_const _ measurableSet_Ioo, smul_eq_mul, mul_one,
    Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
  ring

lemma integral_norm_sq_fourier_indIoo {a : ℝ} (ha : 0 < a) :
    ∫ u : ℝ, ‖𝓕 (indIoo a) u‖ ^ 2 = a := by
  rw [integral_norm_sq_fourier (integrable_indIoo a) (memLp_indIoo a),
    integral_norm_sq_indIoo ha]

lemma norm_fourier_indIoo_le {a : ℝ} (ha : 0 < a) (u : ℝ) :
    ‖𝓕 (indIoo a) u‖ ≤ a := by
  rw [Real.fourier_eq]
  calc
    ‖∫ x : ℝ, Real.fourierChar (-⟪x, u⟫_ℝ) • indIoo a x‖
      ≤ ∫ x : ℝ, ‖Real.fourierChar (-⟪x, u⟫_ℝ) • indIoo a x‖ := norm_integral_le_integral_norm _
    _ = ∫ x : ℝ, (Set.Ioo 0 a).indicator (fun _ ↦ (1 : ℝ)) x := by
        congr 1; ext x
        by_cases hx : x ∈ Set.Ioo 0 a <;> simp [indIoo, hx, Circle.smul_def, Circle.norm_coe]
    _ = a := by
        rw [integral_indicator_const _ measurableSet_Ioo, smul_eq_mul, mul_one,
          Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
        ring

lemma norm_fourier_indIoo_le_inv {a : ℝ} (ha : 0 < a) {u : ℝ} (hu : u ≠ 0) :
    ‖𝓕 (indIoo a) u‖ ≤ 1 / (Real.pi * |u|) := by
  let c : ℂ := -2 * (Real.pi : ℂ) * I * u
  have hc : c ≠ 0 := by
    simp only [c, ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero,
      Complex.ofReal_eq_zero, Real.pi_ne_zero, Complex.I_ne_zero, hu, or_self, not_false_eq_true]
  have hf_eq : 𝓕 (indIoo a) u = ∫ x in Set.Ioo (0 : ℝ) a, Complex.exp (c * (x : ℂ)) := by
    rw [Real.fourier_eq, ← integral_indicator measurableSet_Ioo]
    congr 1; ext x
    by_cases hx : x ∈ Set.Ioo 0 a
    · simp only [indIoo, Set.indicator_of_mem hx, Circle.smul_def, Real.fourierChar_apply,
        RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_one]
      congr 1; simp only [c]; push_cast; ring
    · simp [indIoo, hx]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) a,
      HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c) (Complex.exp (c * (x : ℂ))) x := by
    intro x _
    have hx : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := by
      simpa using (hasDerivAt_id x).ofReal_comp
    have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) (c * 1) x := hx.const_mul c
    have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c)
        (Complex.exp (c * (x : ℂ)) * (c * 1) / c) x := h1.cexp.div_const c
    have hval : Complex.exp (c * (x : ℂ)) * (c * 1) / c = Complex.exp (c * (x : ℂ)) := by
      field_simp [hc]
    rw [hval] at h2
    exact h2
  have hcont : Continuous (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) := by fun_prop
  have hint : ∫ x in Set.Ioo (0 : ℝ) a, Complex.exp (c * (x : ℂ)) =
      (Complex.exp (c * (a : ℂ)) - 1) / c := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    simp [sub_div]
  rw [hf_eq, hint, norm_div]
  have hnum : ‖Complex.exp (c * (a : ℂ)) - 1‖ ≤ 2 := by
    have hre : (c * (a : ℂ)).re = 0 := by simp [c]
    calc
      ‖Complex.exp (c * (a : ℂ)) - 1‖
        ≤ ‖Complex.exp (c * (a : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = Real.exp (c * (a : ℂ)).re + 1 := by rw [Complex.norm_exp, norm_one]
      _ = 2 := by rw [hre, Real.exp_zero]; norm_num
  have hden : ‖c‖ = 2 * Real.pi * |u| := by
    simp only [c, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, abs_of_pos Real.pi_pos, mul_one]
  rw [hden]
  have hpos : 0 < 2 * Real.pi * |u| := by positivity
  calc
    ‖Complex.exp (c * (a : ℂ)) - 1‖ / (2 * Real.pi * |u|)
      ≤ 2 / (2 * Real.pi * |u|) := by gcongr
    _ = 1 / (Real.pi * |u|) := by field_simp [Real.pi_ne_zero, abs_ne_zero.mpr hu]

lemma integral_Ioi_inv_sq {c : ℝ} (hc : 0 < c) :
    ∫ u in Set.Ioi c, (1 / u ^ 2 : ℝ) = 1 / c := by
  have hderiv : ∀ u ∈ Set.Ici c, HasDerivAt (fun x : ℝ ↦ -(x⁻¹)) (1 / u ^ 2) u := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le hc hu
    have h1 : HasDerivAt (fun x : ℝ ↦ -(x⁻¹)) (-(-(u ^ 2)⁻¹)) u :=
      (hasDerivAt_inv hu0.ne').neg
    rw [neg_neg, ← one_div] at h1
    exact h1
  have htop : Tendsto (fun x : ℝ ↦ -(x⁻¹)) atTop (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
  have hint : IntegrableOn (fun u : ℝ ↦ (1 / u ^ 2 : ℝ)) (Set.Ioi c) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv (fun u _ ↦ by positivity) htop
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htop
  simpa [one_div] using hval

lemma integrableOn_Ioi_inv_sq {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun u : ℝ ↦ (1 / u ^ 2 : ℝ)) (Set.Ioi c) := by
  by_contra h
  have h0 := integral_undef h
  rw [integral_Ioi_inv_sq hc] at h0
  have hpos : 0 < 1 / c := by positivity
  linarith

lemma integral_fourier_indIoo_tail_le {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∫ u : ℝ, Set.indicator {u : ℝ | c ≤ |u|} (fun _ ↦ (1 : ℝ)) u * ‖𝓕 (indIoo a) u‖ ^ 2 ≤
      2 / (Real.pi ^ 2 * c) := by
  have hset : MeasurableSet {u : ℝ | c ≤ |u|} :=
    isClosed_le continuous_const continuous_abs |>.measurableSet
  have hrewrite : ∫ u : ℝ, Set.indicator {u : ℝ | c ≤ |u|} (fun _ ↦ (1 : ℝ)) u * ‖𝓕 (indIoo a) u‖ ^ 2 =
      ∫ u in {u : ℝ | c ≤ |u|}, ‖𝓕 (indIoo a) u‖ ^ 2 := by
    rw [← integral_indicator hset]
    congr 1; ext u
    by_cases hu : c ≤ |u| <;> simp [hu]
  rw [hrewrite]
  have hsplit_ae : ({u : ℝ | c ≤ |u|} : Set ℝ) =ᵐ[volume] (Set.Iio (-c) ∪ Set.Ioi c : Set ℝ) := by
    rw [MeasureTheory.ae_eq_set]
    constructor
    · refine measure_mono_null (t := ({-c, c} : Set ℝ)) ?_
        ((Set.toFinite ({-c, c} : Set ℝ)).measure_zero volume)
      intro u ⟨hu1, hu2⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      have h1 : ¬ u < -c := fun h ↦ hu2 (Or.inl h)
      have h2 : ¬ c < u := fun h ↦ hu2 (Or.inr h)
      rcases le_abs.mp (show c ≤ |u| from hu1) with h | h
      · right; linarith
      · left; linarith
    · refine measure_mono_null (t := (∅ : Set ℝ)) ?_ (by simp)
      intro u ⟨hu1, hu2⟩
      exfalso; apply hu2
      rcases hu1 with h | h
      · have : -u ≤ |u| := neg_le_abs u
        show c ≤ |u|; linarith [show u < -c from h]
      · have : u ≤ |u| := le_abs_self u
        show c ≤ |u|; linarith [show c < u from h]
  rw [setIntegral_congr_set hsplit_ae]
  have hdisj : Disjoint (Set.Iio (-c)) (Set.Ioi c) := by
    rw [Set.disjoint_left]
    intro u h1 h2
    simp only [Set.mem_Iio, Set.mem_Ioi] at h1 h2
    linarith
  have hFsq : Integrable (fun u : ℝ ↦ ‖𝓕 (indIoo a) u‖ ^ 2) :=
    (memLp_fourier (integrable_indIoo a) (memLp_indIoo a)).norm.integrable_sq
  rw [setIntegral_union hdisj measurableSet_Ioi hFsq.integrableOn hFsq.integrableOn]
  have hpos_int : ∫ u in Set.Ioi c, ‖𝓕 (indIoo a) u‖ ^ 2 ≤ 1 / (Real.pi ^ 2 * c) := by
    have hdom : IntegrableOn (fun u : ℝ ↦ (1 / Real.pi ^ 2) * (1 / u ^ 2)) (Set.Ioi c) :=
      (integrableOn_Ioi_inv_sq hc).const_mul _
    calc
      ∫ u in Set.Ioi c, ‖𝓕 (indIoo a) u‖ ^ 2
        ≤ ∫ u in Set.Ioi c, (1 / Real.pi ^ 2) * (1 / u ^ 2) := by
          refine setIntegral_mono_on hFsq.integrableOn hdom measurableSet_Ioi fun u hu ↦ ?_
          have hu0 : 0 < u := lt_trans hc hu
          have h1 := norm_fourier_indIoo_le_inv ha hu0.ne'
          have h2 : ‖𝓕 (indIoo a) u‖ ^ 2 ≤ (1 / (Real.pi * |u|)) ^ 2 := by gcongr
          rw [abs_of_pos hu0] at h2
          calc
            ‖𝓕 (indIoo a) u‖ ^ 2 ≤ (1 / (Real.pi * u)) ^ 2 := h2
            _ = (1 / Real.pi ^ 2) * (1 / u ^ 2) := by ring
      _ = (1 / Real.pi ^ 2) * ∫ u in Set.Ioi c, (1 / u ^ 2 : ℝ) := integral_const_mul _ _
      _ = 1 / (Real.pi ^ 2 * c) := by rw [integral_Ioi_inv_sq hc]; ring
  have hneg_int : ∫ u in Set.Iio (-c), ‖𝓕 (indIoo a) u‖ ^ 2 ≤ 1 / (Real.pi ^ 2 * c) := by
    have hcomp : ∫ u in Set.Iio (-c), ‖𝓕 (indIoo a) u‖ ^ 2 =
        ∫ u in Set.Ioi c, ‖𝓕 (indIoo a) (-u)‖ ^ 2 := by
      have himg : Neg.neg '' Set.Ioi c = Set.Iio (-c) := by
        ext u; simp
      rw [← himg, (Measure.measurePreserving_neg volume).setIntegral_image_emb
        (Homeomorph.neg ℝ).measurableEmbedding]
    rw [hcomp]
    have hdom : IntegrableOn (fun u : ℝ ↦ (1 / Real.pi ^ 2) * (1 / u ^ 2)) (Set.Ioi c) :=
      (integrableOn_Ioi_inv_sq hc).const_mul _
    have hFneg : IntegrableOn (fun u : ℝ ↦ ‖𝓕 (indIoo a) (-u)‖ ^ 2) (Set.Ioi c) :=
      (hFsq.comp_neg).integrableOn
    calc
      ∫ u in Set.Ioi c, ‖𝓕 (indIoo a) (-u)‖ ^ 2
        ≤ ∫ u in Set.Ioi c, (1 / Real.pi ^ 2) * (1 / u ^ 2) := by
          refine setIntegral_mono_on hFneg hdom measurableSet_Ioi fun u hu ↦ ?_
          have hu0 : 0 < u := lt_trans hc hu
          have h1 := norm_fourier_indIoo_le_inv ha (neg_ne_zero.mpr hu0.ne')
          have h2 : ‖𝓕 (indIoo a) (-u)‖ ^ 2 ≤ (1 / (Real.pi * |-u|)) ^ 2 := by gcongr
          rw [abs_neg, abs_of_pos hu0] at h2
          calc
            ‖𝓕 (indIoo a) (-u)‖ ^ 2 ≤ (1 / (Real.pi * u)) ^ 2 := h2
            _ = (1 / Real.pi ^ 2) * (1 / u ^ 2) := by ring
      _ = (1 / Real.pi ^ 2) * ∫ u in Set.Ioi c, (1 / u ^ 2 : ℝ) := integral_const_mul _ _
      _ = 1 / (Real.pi ^ 2 * c) := by rw [integral_Ioi_inv_sq hc]; ring
  have hsum : 1 / (Real.pi ^ 2 * c) + 1 / (Real.pi ^ 2 * c) = 2 / (Real.pi ^ 2 * c) := by ring
  linarith

lemma integral_fourier_indIoo_small_le {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∫ u : ℝ, Set.indicator {u : ℝ | |u| ≤ c} (fun _ ↦ (1 : ℝ)) u * ‖𝓕 (indIoo a) u‖ ^ 2 ≤
      2 * c * a ^ 2 := by
  have hIcc : ({u : ℝ | |u| ≤ c} : Set ℝ) = Set.Icc (-c) c := by ext u; simp [abs_le]
  have hrewrite : ∫ u : ℝ, Set.indicator {u : ℝ | |u| ≤ c} (fun _ ↦ (1 : ℝ)) u * ‖𝓕 (indIoo a) u‖ ^ 2 =
      ∫ u in Set.Icc (-c) c, ‖𝓕 (indIoo a) u‖ ^ 2 := by
    rw [hIcc, ← integral_indicator measurableSet_Icc]
    congr 1; ext u
    by_cases hu : u ∈ Set.Icc (-c) c <;> simp [hu]
  rw [hrewrite]
  have hFsq : Integrable (fun u : ℝ ↦ ‖𝓕 (indIoo a) u‖ ^ 2) :=
    (memLp_fourier (integrable_indIoo a) (memLp_indIoo a)).norm.integrable_sq
  have hdom : IntegrableOn (fun _ : ℝ ↦ a ^ 2) (Set.Icc (-c) c) :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  calc
    ∫ u in Set.Icc (-c) c, ‖𝓕 (indIoo a) u‖ ^ 2
      ≤ ∫ _ in Set.Icc (-c) c, a ^ 2 := by
        refine setIntegral_mono_on hFsq.integrableOn hdom measurableSet_Icc fun u _ ↦ ?_
        have h := norm_fourier_indIoo_le ha u
        nlinarith [norm_nonneg (𝓕 (indIoo a) u)]
    _ = 2 * c * a ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith)]
        ring

/-! 1D square wave `wave M` on `(0, 2M)` -/

def evenZ (M : ℕ) : Set ℝ :=
  ⋃ k : Fin (M ^ 2), Set.Ioo ((2 * (k : ℕ) : ℝ) / (M : ℝ)) ((2 * (k : ℕ) + 1 : ℝ) / (M : ℝ))

def oddZ (M : ℕ) : Set ℝ :=
  ⋃ k : Fin (M ^ 2), Set.Ioo ((2 * (k : ℕ) + 1 : ℝ) / (M : ℝ)) ((2 * (k : ℕ) + 2 : ℝ) / (M : ℝ))

lemma measurableSet_evenZ (M : ℕ) : MeasurableSet (evenZ M) :=
  MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo

lemma measurableSet_oddZ (M : ℕ) : MeasurableSet (oddZ M) :=
  MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo

lemma pairwiseDisjoint_evenZ {M : ℕ} (hM : 1 ≤ M) :
    Pairwise fun i j : Fin (M ^ 2) ↦
      Disjoint (Set.Ioo ((2 * (i : ℕ) : ℝ) / (M : ℝ)) ((2 * (i : ℕ) + 1 : ℝ) / (M : ℝ)))
        (Set.Ioo ((2 * (j : ℕ) : ℝ) / (M : ℝ)) ((2 * (j : ℕ) + 1 : ℝ) / (M : ℝ))) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro z hi hj
  have hMpos : (0 : ℝ) < M := by positivity
  simp only [Set.mem_Ioo] at hi hj
  have h1 : (2 * (i : ℕ) : ℝ) < 2 * (j : ℕ) + 1 :=
    (div_lt_div_iff_of_pos_right hMpos).mp (lt_trans hi.1 hj.2)
  have h2 : (2 * (j : ℕ) : ℝ) < 2 * (i : ℕ) + 1 :=
    (div_lt_div_iff_of_pos_right hMpos).mp (lt_trans hj.1 hi.2)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · have : (2 * (i : ℕ) + 1 : ℝ) ≤ 2 * (j : ℕ) := by
      exact_mod_cast (show 2 * (i : ℕ) + 1 ≤ 2 * (j : ℕ) by omega)
    linarith
  · have : (2 * (j : ℕ) + 1 : ℝ) ≤ 2 * (i : ℕ) := by
      exact_mod_cast (show 2 * (j : ℕ) + 1 ≤ 2 * (i : ℕ) by omega)
    linarith

lemma pairwiseDisjoint_oddZ {M : ℕ} (hM : 1 ≤ M) :
    Pairwise fun i j : Fin (M ^ 2) ↦
      Disjoint (Set.Ioo ((2 * (i : ℕ) + 1 : ℝ) / (M : ℝ)) ((2 * (i : ℕ) + 2 : ℝ) / (M : ℝ)))
        (Set.Ioo ((2 * (j : ℕ) + 1 : ℝ) / (M : ℝ)) ((2 * (j : ℕ) + 2 : ℝ) / (M : ℝ))) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro z hi hj
  have hMpos : (0 : ℝ) < M := by positivity
  simp only [Set.mem_Ioo] at hi hj
  have h1 : (2 * (i : ℕ) + 1 : ℝ) < 2 * (j : ℕ) + 2 :=
    (div_lt_div_iff_of_pos_right hMpos).mp (lt_trans hi.1 hj.2)
  have h2 : (2 * (j : ℕ) + 1 : ℝ) < 2 * (i : ℕ) + 2 :=
    (div_lt_div_iff_of_pos_right hMpos).mp (lt_trans hj.1 hi.2)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · have : (2 * (i : ℕ) + 2 : ℝ) ≤ 2 * (j : ℕ) + 1 := by
      exact_mod_cast (show 2 * (i : ℕ) + 2 ≤ 2 * (j : ℕ) + 1 by omega)
    linarith
  · have : (2 * (j : ℕ) + 2 : ℝ) ≤ 2 * (i : ℕ) + 1 := by
      exact_mod_cast (show 2 * (j : ℕ) + 2 ≤ 2 * (i : ℕ) + 1 by omega)
    linarith

lemma disjoint_evenZ_oddZ {M : ℕ} (hM : 1 ≤ M) : Disjoint (evenZ M) (oddZ M) := by
  rw [Set.disjoint_left]
  intro z he ho
  simp only [evenZ, oddZ, Set.mem_iUnion, Set.mem_Ioo] at he ho
  rcases he with ⟨i, hi1, hi2⟩
  rcases ho with ⟨j, hj1, hj2⟩
  have hMpos : (0 : ℝ) < M := by positivity
  have h1 : (2 * (i : ℕ) : ℝ) < 2 * (j : ℕ) + 2 :=
    (div_lt_div_iff_of_pos_right hMpos).mp (lt_trans hi1 hj2)
  have h2 : (2 * (j : ℕ) + 1 : ℝ) < 2 * (i : ℕ) + 1 :=
    (div_lt_div_iff_of_pos_right hMpos).mp (lt_trans hj1 hi2)
  have h1N : 2 * (i : ℕ) < 2 * (j : ℕ) + 2 := by exact_mod_cast h1
  have h2N : 2 * (j : ℕ) + 1 < 2 * (i : ℕ) + 1 := by exact_mod_cast h2
  omega

lemma volume_evenZ {M : ℕ} (hM : 1 ≤ M) :
    volume (evenZ M) = ENNReal.ofReal (M : ℝ) := by
  have hMpos : (0 : ℝ) < M := by positivity
  unfold evenZ
  rw [measure_iUnion (pairwiseDisjoint_evenZ hM) (fun _ ↦ measurableSet_Ioo)]
  simp only [Real.volume_Ioo]
  have hlen : ∀ k : Fin (M ^ 2),
      ((2 * (k : ℕ) + 1 : ℝ) / (M : ℝ)) - ((2 * (k : ℕ) : ℝ) / (M : ℝ)) = 1 / (M : ℝ) := by
    intro k; field_simp [hMpos.ne']; ring
  simp_rw [hlen, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (M ^ 2 : ℕ))]
  congr 1
  push_cast
  field_simp [hMpos.ne']

lemma volume_oddZ {M : ℕ} (hM : 1 ≤ M) :
    volume (oddZ M) = ENNReal.ofReal (M : ℝ) := by
  have hMpos : (0 : ℝ) < M := by positivity
  unfold oddZ
  rw [measure_iUnion (pairwiseDisjoint_oddZ hM) (fun _ ↦ measurableSet_Ioo)]
  simp only [Real.volume_Ioo]
  have hlen : ∀ k : Fin (M ^ 2),
      ((2 * (k : ℕ) + 2 : ℝ) / (M : ℝ)) - ((2 * (k : ℕ) + 1 : ℝ) / (M : ℝ)) = 1 / (M : ℝ) := by
    intro k; field_simp [hMpos.ne']; ring
  simp_rw [hlen, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (M ^ 2 : ℕ))]
  congr 1
  push_cast
  field_simp [hMpos.ne']

lemma volume_symmDiff_evenZ_oddZ_eq_zero {M : ℕ} (hM : 1 ≤ M) :
    volume (symmDiff (evenZ M ∪ oddZ M) (Set.Ioo (0 : ℝ) (2 * (M : ℝ)))) = 0 := by
  have hMpos : (0 : ℝ) < M := by positivity
  have hsub : evenZ M ∪ oddZ M ⊆ Set.Ioo (0 : ℝ) (2 * (M : ℝ)) := by
    intro z hz
    simp only [Set.mem_union, evenZ, oddZ, Set.mem_iUnion, Set.mem_Ioo] at hz
    rcases hz with ⟨k, hk1, hk2⟩ | ⟨k, hk1, hk2⟩
    · refine ⟨lt_of_le_of_lt (by positivity) hk1, lt_of_lt_of_le hk2 ?_⟩
      rw [div_le_iff₀ hMpos]
      have : (2 * (k : ℕ) + 1 : ℝ) ≤ 2 * (M ^ 2 : ℕ) := by
        exact_mod_cast (show 2 * (k : ℕ) + 1 ≤ 2 * M ^ 2 by omega)
      push_cast at this; nlinarith
    · refine ⟨lt_of_le_of_lt (by positivity) hk1, lt_of_lt_of_le hk2 ?_⟩
      rw [div_le_iff₀ hMpos]
      have : (2 * (k : ℕ) + 2 : ℝ) ≤ 2 * (M ^ 2 : ℕ) := by
        exact_mod_cast (show 2 * (k : ℕ) + 2 ≤ 2 * M ^ 2 by omega)
      push_cast at this; nlinarith
  have hdiff_sub : Set.Ioo (0 : ℝ) (2 * (M : ℝ)) \ (evenZ M ∪ oddZ M) ⊆
      (fun j : Fin (2 * M ^ 2 + 1) ↦ ((j : ℕ) : ℝ) / (M : ℝ)) '' Set.univ := by
    intro z ⟨⟨hz0, hz1⟩, hnot⟩
    have hzm_pos : 0 < z * (M : ℝ) := mul_pos hz0 hMpos
    have hzm_lt : z * (M : ℝ) < (2 * M ^ 2 : ℕ) := by
      push_cast; nlinarith
    let n : ℕ := Nat.floor (z * (M : ℝ))
    have hn_le : (n : ℝ) ≤ z * (M : ℝ) := Nat.floor_le hzm_pos.le
    have hn_lt : z * (M : ℝ) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hn_bound : n < 2 * M ^ 2 := by
      have : (n : ℝ) < (2 * M ^ 2 : ℕ) := lt_of_le_of_lt hn_le hzm_lt
      exact_mod_cast this
    by_cases heq : (n : ℝ) = z * (M : ℝ)
    · refine ⟨⟨n, by omega⟩, Set.mem_univ _, ?_⟩
      change (n : ℝ) / (M : ℝ) = z
      rw [heq]; field_simp [hMpos.ne']
    · exfalso
      have hn_strict : (n : ℝ) < z * (M : ℝ) := lt_of_le_of_ne hn_le heq
      apply hnot
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · left
        simp only [evenZ, Set.mem_iUnion, Set.mem_Ioo]
        refine ⟨⟨k, by omega⟩, ?_, ?_⟩
        · rw [div_lt_iff₀ hMpos]
          rw [show (2 * (k : ℕ) : ℝ) = (n : ℝ) by exact_mod_cast (by omega : 2 * k = n)]
          exact hn_strict
        · rw [lt_div_iff₀ hMpos]
          rw [show (2 * (k : ℕ) + 1 : ℝ) = (n : ℝ) + 1 by exact_mod_cast (by omega : 2 * k + 1 = n + 1)]
          exact hn_lt
      · right
        simp only [oddZ, Set.mem_iUnion, Set.mem_Ioo]
        refine ⟨⟨k, by omega⟩, ?_, ?_⟩
        · rw [div_lt_iff₀ hMpos]
          rw [show (2 * (k : ℕ) + 1 : ℝ) = (n : ℝ) by exact_mod_cast (by omega : 2 * k + 1 = n)]
          exact hn_strict
        · rw [lt_div_iff₀ hMpos]
          rw [show (2 * (k : ℕ) + 2 : ℝ) = (n : ℝ) + 1 by exact_mod_cast (by omega : 2 * k + 2 = n + 1)]
          exact hn_lt
  have hfin : ((fun j : Fin (2 * M ^ 2 + 1) ↦ ((j : ℕ) : ℝ) / (M : ℝ)) '' Set.univ).Finite :=
    Set.finite_univ.image _
  rw [symmDiff_def]
  have hemp : (evenZ M ∪ oddZ M) \ Set.Ioo (0 : ℝ) (2 * (M : ℝ)) = ∅ :=
    Set.sdiff_eq_empty.mpr hsub
  change volume (((evenZ M ∪ oddZ M) \ Set.Ioo (0 : ℝ) (2 * (M : ℝ))) ∪
    (Set.Ioo (0 : ℝ) (2 * (M : ℝ)) \ (evenZ M ∪ oddZ M))) = 0
  rw [hemp, Set.empty_union]
  exact measure_mono_null hdiff_sub (hfin.measure_zero volume)

noncomputable def wave (M : ℕ) : ℝ → ℂ :=
  (evenZ M).indicator (fun _ ↦ (1 : ℂ)) - (oddZ M).indicator (fun _ ↦ (1 : ℂ))

lemma integrable_wave {M : ℕ} (hM : 1 ≤ M) : Integrable (wave M) := by
  have h1 : Integrable ((evenZ M).indicator fun _ ↦ (1 : ℂ)) :=
    (integrableOn_const (by rw [volume_evenZ hM]; exact ENNReal.ofReal_ne_top)).integrable_indicator
      (measurableSet_evenZ M)
  have h2 : Integrable ((oddZ M).indicator fun _ ↦ (1 : ℂ)) :=
    (integrableOn_const (by rw [volume_oddZ hM]; exact ENNReal.ofReal_ne_top)).integrable_indicator
      (measurableSet_oddZ M)
  exact h1.sub h2

lemma memLp_wave {M : ℕ} (hM : 1 ≤ M) : MemLp (wave M) 2 := by
  have h1 : MemLp ((evenZ M).indicator fun _ ↦ (1 : ℂ)) 2 :=
    memLp_indicator_const 2 (measurableSet_evenZ M) 1
      (Or.inr (by rw [volume_evenZ hM]; exact ENNReal.ofReal_ne_top))
  have h2 : MemLp ((oddZ M).indicator fun _ ↦ (1 : ℂ)) 2 :=
    memLp_indicator_const 2 (measurableSet_oddZ M) 1
      (Or.inr (by rw [volume_oddZ hM]; exact ENNReal.ofReal_ne_top))
  exact h1.sub h2

lemma integral_norm_sq_wave {M : ℕ} (hM : 1 ≤ M) :
    ∫ z : ℝ, ‖wave M z‖ ^ 2 = 2 * (M : ℝ) := by
  have hdisj := disjoint_evenZ_oddZ hM
  have heq : (fun z : ℝ ↦ ‖wave M z‖ ^ 2) =
      (evenZ M ∪ oddZ M).indicator fun _ ↦ (1 : ℝ) := by
    ext z
    by_cases he : z ∈ evenZ M
    · have ho : z ∉ oddZ M := Set.disjoint_left.mp hdisj he
      simp [wave, he, ho]
    · by_cases ho : z ∈ oddZ M
      · simp [wave, he, ho]
      · simp [wave, he, ho]
  rw [heq, integral_indicator_const _ ((measurableSet_evenZ M).union (measurableSet_oddZ M)),
    smul_eq_mul, mul_one, Measure.real, measure_union hdisj (measurableSet_oddZ M),
    volume_evenZ hM, volume_oddZ hM, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  ring

lemma integral_norm_sq_fourier_wave {M : ℕ} (hM : 1 ≤ M) :
    ∫ u : ℝ, ‖𝓕 (wave M) u‖ ^ 2 = 2 * (M : ℝ) := by
  rw [integral_norm_sq_fourier (integrable_wave hM) (memLp_wave hM),
    integral_norm_sq_wave hM]

lemma norm_one_sub_cexp_le (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp (↑(2 * Real.pi * θ) * I)‖ ≤ 2 * Real.pi * |θ| := by
  set t : ℝ := 2 * Real.pi * θ
  have hsq : ‖(1 : ℂ) - Complex.exp ((t : ℂ) * I)‖ ^ 2 ≤ (|t|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
      Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_sub, neg_mul]
    have hneg : -(Real.sin t * -Real.sin t) = Real.sin t * Real.sin t := by ring
    have htrig : (1 - Real.cos t) * (1 - Real.cos t) + Real.sin t * Real.sin t =
        4 * (Real.sin (t / 2)) ^ 2 := by
      have h1 : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
        have := Real.cos_two_mul' (t / 2)
        have hsc := Real.sin_sq_add_cos_sq (t / 2)
        rw [show 2 * (t / 2) = t by ring] at this
        linarith
      have hsc := Real.sin_sq_add_cos_sq t
      nlinarith
    rw [hneg, htrig]
    have hsin : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
    have hsin2 : (Real.sin (t / 2)) ^ 2 ≤ (t / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (t / 2)), ← sq_abs (t / 2)]
      gcongr
    rw [sq_abs]
    linarith
  have hnonneg : 0 ≤ |t| := abs_nonneg t
  have hnorm_nonneg : 0 ≤ ‖(1 : ℂ) - Complex.exp ((t : ℂ) * I)‖ := norm_nonneg _
  have hle : ‖(1 : ℂ) - Complex.exp ((t : ℂ) * I)‖ ≤ |t| := by nlinarith
  calc
    ‖(1 : ℂ) - Complex.exp ((t : ℂ) * I)‖ ≤ |2 * Real.pi * θ| := hle
    _ = 2 * Real.pi * |θ| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]

lemma norm_fourier_wave_le {M : ℕ} (hM : 1 ≤ M) (u : ℝ) :
    ‖𝓕 (wave M) u‖ ≤ 2 * Real.pi * |u| := by
  have hMpos : (0 : ℝ) < M := by positivity
  have h1M : (0 : ℝ) < 1 / (M : ℝ) := by positivity
  let e_u : ℝ → ℂ := fun z ↦ Complex.exp (↑(2 * Real.pi * (-z * u)) * I)
  have hfeq : 𝓕 (wave M) u = (∫ z in evenZ M, e_u z) - (∫ z in oddZ M, e_u z) := by
    have he1 : Integrable ((evenZ M).indicator fun _ ↦ (1 : ℂ)) :=
      (integrableOn_const (by rw [volume_evenZ hM]; exact ENNReal.ofReal_ne_top)).integrable_indicator
        (measurableSet_evenZ M)
    have ho1 : Integrable ((oddZ M).indicator fun _ ↦ (1 : ℂ)) :=
      (integrableOn_const (by rw [volume_oddZ hM]; exact ENNReal.ofReal_ne_top)).integrable_indicator
        (measurableSet_oddZ M)
    rw [Real.fourier_eq]
    have hsplit : (fun z : ℝ ↦ Real.fourierChar (-⟪z, u⟫_ℝ) • wave M z) =
        fun z ↦ Real.fourierChar (-⟪z, u⟫_ℝ) • (evenZ M).indicator (fun _ ↦ (1 : ℂ)) z -
          Real.fourierChar (-⟪z, u⟫_ℝ) • (oddZ M).indicator (fun _ ↦ (1 : ℂ)) z := by
      ext z; simp [wave, smul_sub]
    rw [hsplit, integral_sub ((Real.fourierIntegral_convergent_iff u).mpr he1)
      ((Real.fourierIntegral_convergent_iff u).mpr ho1)]
    congr 1
    · rw [← integral_indicator (measurableSet_evenZ M)]
      congr 1; ext z; by_cases hz : z ∈ evenZ M <;>
        simp [e_u, hz, Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply, mul_comm]
    · rw [← integral_indicator (measurableSet_oddZ M)]
      congr 1; ext z; by_cases hz : z ∈ oddZ M <;>
        simp [e_u, hz, Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply, mul_comm]
  have hint_char : ∀ S : Set ℝ, volume S < ∞ → IntegrableOn e_u S := by
    intro S hS
    have hdom : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) S := integrableOn_const hS.ne
    refine hdom.mono' (Continuous.aestronglyMeasurable (by unfold e_u; fun_prop))
      (ae_of_all _ fun z ↦ ?_)
    simp [e_u, Complex.norm_exp]
  have he_sum : ∫ z in evenZ M, e_u z =
      ∑ k : Fin (M ^ 2), ∫ z in Set.Ioo ((2 * (k : ℕ) : ℝ) / (M : ℝ)) ((2 * (k : ℕ) + 1 : ℝ) / (M : ℝ)),
        e_u z := by
    unfold evenZ
    rw [integral_iUnion_fintype (fun _ ↦ measurableSet_Ioo) (pairwiseDisjoint_evenZ hM)
      (fun k ↦ hint_char _ (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top))]
  have ho_sum : ∫ z in oddZ M, e_u z =
      ∑ k : Fin (M ^ 2), ∫ z in Set.Ioo ((2 * (k : ℕ) + 1 : ℝ) / (M : ℝ)) ((2 * (k : ℕ) + 2 : ℝ) / (M : ℝ)),
        e_u z := by
    unfold oddZ
    rw [integral_iUnion_fintype (fun _ ↦ measurableSet_Ioo) (pairwiseDisjoint_oddZ hM)
      (fun k ↦ hint_char _ (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top))]
  rw [hfeq, he_sum, ho_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ k : Fin (M ^ 2),
      ‖(∫ z in Set.Ioo ((2 * (k : ℕ) : ℝ) / (M : ℝ)) ((2 * (k : ℕ) + 1 : ℝ) / (M : ℝ)), e_u z) -
        (∫ z in Set.Ioo ((2 * (k : ℕ) + 1 : ℝ) / (M : ℝ)) ((2 * (k : ℕ) + 2 : ℝ) / (M : ℝ)), e_u z)‖ ≤
        2 * Real.pi * |u| / (M : ℝ) ^ 2 := by
    intro k
    let a := (2 * (k : ℕ) : ℝ) / (M : ℝ)
    let b := (2 * (k : ℕ) + 1 : ℝ) / (M : ℝ)
    have hI1 : Set.Ioo a b = (a + ·) '' Set.Ioo 0 (1 / (M : ℝ)) := by
      ext z; simp only [Set.mem_Ioo, Set.mem_image]
      constructor
      · intro ⟨h1, h2⟩
        refine ⟨z - a, ⟨by linarith, ?_⟩, by ring⟩
        simp only [a, b] at h2 ⊢; field_simp [hMpos.ne'] at h2 ⊢; linarith
      · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
        refine ⟨by linarith, ?_⟩
        simp only [a, b] at ht2 ⊢; field_simp [hMpos.ne'] at ht2 ⊢; linarith
    have hI2 : Set.Ioo b ((2 * (k : ℕ) + 2 : ℝ) / (M : ℝ)) =
        (b + ·) '' Set.Ioo 0 (1 / (M : ℝ)) := by
      ext z; simp only [Set.mem_Ioo, Set.mem_image]
      constructor
      · intro ⟨h1, h2⟩
        refine ⟨z - b, ⟨by linarith, ?_⟩, by ring⟩
        simp only [b] at h2 ⊢; field_simp [hMpos.ne'] at h2 ⊢; linarith
      · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
        refine ⟨by linarith, ?_⟩
        simp only [b] at ht2 ⊢; field_simp [hMpos.ne'] at ht2 ⊢; linarith
    have hshift1 : ∫ z in Set.Ioo a b, e_u z = ∫ t in Set.Ioo 0 (1 / (M : ℝ)), e_u (a + t) := by
      rw [hI1, (measurePreserving_add_left volume a).setIntegral_image_emb
        (Homeomorph.addLeft a).measurableEmbedding]
    have hshift2 : ∫ z in Set.Ioo b ((2 * (k : ℕ) + 2 : ℝ) / (M : ℝ)), e_u z =
        ∫ t in Set.Ioo 0 (1 / (M : ℝ)), e_u (b + t) := by
      rw [hI2, (measurePreserving_add_left volume b).setIntegral_image_emb
        (Homeomorph.addLeft b).measurableEmbedding]
    rw [hshift1, hshift2]
    have hfactor : ∀ t : ℝ, e_u (b + t) =
        Complex.exp (↑(2 * Real.pi * (-(1 / (M : ℝ)) * u)) * I) * e_u (a + t) := by
      intro t
      simp only [e_u]
      rw [← Complex.exp_add]
      congr 1
      have hba : -(b + t) * u = (-(1 / (M : ℝ)) * u) + (-(a + t) * u) := by
        simp only [a, b]; field_simp [hMpos.ne']; ring
      rw [hba]; push_cast; ring
    simp_rw [hfactor]
    rw [integral_const_mul]
    have hsub_eq : (∫ t in Set.Ioo 0 (1 / (M : ℝ)), e_u (a + t)) -
        Complex.exp (↑(2 * Real.pi * (-(1 / (M : ℝ)) * u)) * I) *
          (∫ t in Set.Ioo 0 (1 / (M : ℝ)), e_u (a + t)) =
        ((1 : ℂ) - Complex.exp (↑(2 * Real.pi * (-(1 / (M : ℝ)) * u)) * I)) *
          (∫ t in Set.Ioo 0 (1 / (M : ℝ)), e_u (a + t)) := by ring
    rw [hsub_eq, norm_mul]
    have hnorm1 : ‖(1 : ℂ) - Complex.exp (↑(2 * Real.pi * (-(1 / (M : ℝ)) * u)) * I)‖ ≤
        2 * Real.pi * |u| / (M : ℝ) := by
      refine (norm_one_sub_cexp_le _).trans ?_
      rw [abs_mul, abs_neg, abs_of_pos h1M]
      exact le_of_eq (by ring)
    have hnorm2 : ‖∫ t in Set.Ioo 0 (1 / (M : ℝ)), e_u (a + t)‖ ≤ 1 / (M : ℝ) := by
      calc
        ‖∫ t in Set.Ioo 0 (1 / (M : ℝ)), e_u (a + t)‖
          ≤ ∫ t in Set.Ioo 0 (1 / (M : ℝ)), ‖e_u (a + t)‖ := norm_integral_le_integral_norm _
        _ = ∫ _ in Set.Ioo 0 (1 / (M : ℝ)), (1 : ℝ) := by
            congr 1; ext t; simp [e_u, Complex.norm_exp]
        _ = 1 / (M : ℝ) := by
            rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo,
              sub_zero, ENNReal.toReal_ofReal h1M.le]
    calc
      ‖(1 : ℂ) - Complex.exp (↑(2 * Real.pi * (-(1 / (M : ℝ)) * u)) * I)‖ *
          ‖∫ t in Set.Ioo 0 (1 / (M : ℝ)), e_u (a + t)‖
        ≤ (2 * Real.pi * |u| / (M : ℝ)) * (1 / (M : ℝ)) :=
          mul_le_mul hnorm1 hnorm2 (norm_nonneg _) (by positivity)
      _ = 2 * Real.pi * |u| / (M : ℝ) ^ 2 := by ring
  calc
    ‖∑ k : Fin (M ^ 2), ((∫ z in Set.Ioo ((2 * (k : ℕ) : ℝ) / (M : ℝ)) ((2 * (k : ℕ) + 1 : ℝ) / (M : ℝ)), e_u z) -
        (∫ z in Set.Ioo ((2 * (k : ℕ) + 1 : ℝ) / (M : ℝ)) ((2 * (k : ℕ) + 2 : ℝ) / (M : ℝ)), e_u z))‖
      ≤ ∑ k : Fin (M ^ 2), ‖(∫ z in Set.Ioo ((2 * (k : ℕ) : ℝ) / (M : ℝ)) ((2 * (k : ℕ) + 1 : ℝ) / (M : ℝ)), e_u z) -
        (∫ z in Set.Ioo ((2 * (k : ℕ) + 1 : ℝ) / (M : ℝ)) ((2 * (k : ℕ) + 2 : ℝ) / (M : ℝ)), e_u z)‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin (M ^ 2), (2 * Real.pi * |u| / (M : ℝ) ^ 2) := Finset.sum_le_sum fun k _ ↦ hterm k
    _ = 2 * Real.pi * |u| := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
        field_simp [hMpos.ne']

lemma integral_fourier_wave_small_le {M : ℕ} (hM : 1 ≤ M) {c : ℝ} (hc : 0 < c) :
    ∫ u : ℝ, Set.indicator {u : ℝ | |u| ≤ c} (fun _ ↦ (1 : ℝ)) u * ‖𝓕 (wave M) u‖ ^ 2 ≤
      8 * Real.pi ^ 2 * c ^ 3 := by
  have hIcc : ({u : ℝ | |u| ≤ c} : Set ℝ) = Set.Icc (-c) c := by ext u; simp [abs_le]
  have hrewrite : ∫ u : ℝ, Set.indicator {u : ℝ | |u| ≤ c} (fun _ ↦ (1 : ℝ)) u * ‖𝓕 (wave M) u‖ ^ 2 =
      ∫ u in Set.Icc (-c) c, ‖𝓕 (wave M) u‖ ^ 2 := by
    rw [hIcc, ← integral_indicator measurableSet_Icc]
    congr 1; ext u
    by_cases hu : u ∈ Set.Icc (-c) c <;> simp [hu]
  rw [hrewrite]
  have hFsq : Integrable (fun u : ℝ ↦ ‖𝓕 (wave M) u‖ ^ 2) :=
    (memLp_fourier (integrable_wave hM) (memLp_wave hM)).norm.integrable_sq
  have hdom : IntegrableOn (fun _ : ℝ ↦ (2 * Real.pi * c) ^ 2) (Set.Icc (-c) c) :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  calc
    ∫ u in Set.Icc (-c) c, ‖𝓕 (wave M) u‖ ^ 2
      ≤ ∫ _ in Set.Icc (-c) c, (2 * Real.pi * c) ^ 2 := by
        refine setIntegral_mono_on hFsq.integrableOn hdom measurableSet_Icc fun u hu ↦ ?_
        have habs : |u| ≤ c := abs_le.mpr hu
        have h1 : ‖𝓕 (wave M) u‖ ≤ 2 * Real.pi * c :=
          (norm_fourier_wave_le hM u).trans (by gcongr)
        nlinarith [norm_nonneg (𝓕 (wave M) u)]
    _ = 8 * Real.pi ^ 2 * c ^ 3 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith)]
        ring

/-! #### 4C: Lower bound on `quadForm` for the ideal slabs `idealA M`, `idealB M` -/

def idealA (M : ℕ) : Set Space := box3 (Set.Ioo 0 1) (Set.Ioo 0 1) (evenZ M)
def idealB (M : ℕ) : Set Space := box3 (Set.Ioo 0 1) (Set.Ioo 0 1) (oddZ M)

lemma measurableSet_idealA (M : ℕ) : MeasurableSet (idealA M) :=
  measurableSet_box3 measurableSet_Ioo measurableSet_Ioo (measurableSet_evenZ M)

lemma measurableSet_idealB (M : ℕ) : MeasurableSet (idealB M) :=
  measurableSet_box3 measurableSet_Ioo measurableSet_Ioo (measurableSet_oddZ M)

lemma volume_idealA {M : ℕ} (hM : 1 ≤ M) :
    volume (idealA M) = ENNReal.ofReal (M : ℝ) := by
  unfold idealA
  rw [volume_box3, Real.volume_Ioo, volume_evenZ hM]
  simp

lemma volume_idealB {M : ℕ} (hM : 1 ≤ M) :
    volume (idealB M) = ENNReal.ofReal (M : ℝ) := by
  unfold idealB
  rw [volume_box3, Real.volume_Ioo, volume_oddZ hM]
  simp

lemma fourier_ideal_plus {M : ℕ} (hM : 1 ≤ M) (ξ : Space) :
    𝓕 (((idealA M).indicator fun _ ↦ (1 : ℂ)) + ((idealB M).indicator fun _ ↦ (1 : ℂ))) ξ =
      𝓕 (indIoo 1) (ξ 0) * 𝓕 (indIoo 1) (ξ 1) * 𝓕 (indIoo (2 * (M : ℝ))) (ξ 2) := by
  have hdisj := disjoint_evenZ_oddZ hM
  have hZ := volume_symmDiff_evenZ_oddZ_eq_zero hM
  have hbad : volume (box3 Set.univ Set.univ
      (symmDiff (evenZ M ∪ oddZ M) (Set.Ioo 0 (2 * (M : ℝ))))) = 0 := by
    rw [volume_box3, hZ]; simp
  have hae_z : ∀ᵐ x : Space ∂volume,
      (x 2 ∈ evenZ M ∪ oddZ M) ↔ (x 2 ∈ Set.Ioo (0 : ℝ) (2 * (M : ℝ))) := by
    rw [ae_iff]
    refine measure_mono_null ?_ hbad
    intro x hx
    have hnot : ¬((x 2 ∈ evenZ M ∪ oddZ M) ↔ (x 2 ∈ Set.Ioo (0 : ℝ) (2 * (M : ℝ)))) := hx
    refine ⟨Set.mem_univ _, Set.mem_univ _, ?_⟩
    rw [symmDiff_def]
    by_cases h1 : x 2 ∈ evenZ M ∪ oddZ M
    · exact Or.inl ⟨h1, fun h2 ↦ hnot ⟨fun _ ↦ h2, fun _ ↦ h1⟩⟩
    · have h2 : x 2 ∈ Set.Ioo (0 : ℝ) (2 * (M : ℝ)) := by
        by_contra h2; exact hnot ⟨fun h ↦ (h1 h).elim, fun h ↦ (h2 h).elim⟩
      exact Or.inr ⟨h2, h1⟩
  have hplus_ae : (((idealA M).indicator fun _ ↦ (1 : ℂ)) + ((idealB M).indicator fun _ ↦ (1 : ℂ))) =ᵐ[volume]
      prod3 (indIoo 1) (indIoo 1) (indIoo (2 * (M : ℝ))) := by
    filter_upwards [hae_z] with x hx
    simp only [Pi.add_apply, prod3, indIoo]
    by_cases h0 : x 0 ∈ Set.Ioo (0 : ℝ) 1
    · by_cases h1 : x 1 ∈ Set.Ioo (0 : ℝ) 1
      · by_cases he : x 2 ∈ evenZ M
        · have ho : x 2 ∉ oddZ M := Set.disjoint_left.mp hdisj he
          have hI : x 2 ∈ Set.Ioo (0 : ℝ) (2 * (M : ℝ)) := hx.mp (Or.inl he)
          have hA : x ∈ idealA M := ⟨h0, h1, he⟩
          have hB : x ∉ idealB M := fun h ↦ ho h.2.2
          rw [Set.indicator_of_mem hA, Set.indicator_of_notMem hB,
            Set.indicator_of_mem h0, Set.indicator_of_mem h1, Set.indicator_of_mem hI]
          ring
        · by_cases ho : x 2 ∈ oddZ M
          · have hI : x 2 ∈ Set.Ioo (0 : ℝ) (2 * (M : ℝ)) := hx.mp (Or.inr ho)
            have hA : x ∉ idealA M := fun h ↦ he h.2.2
            have hB : x ∈ idealB M := ⟨h0, h1, ho⟩
            rw [Set.indicator_of_notMem hA, Set.indicator_of_mem hB,
              Set.indicator_of_mem h0, Set.indicator_of_mem h1, Set.indicator_of_mem hI]
            ring
          · have hI : x 2 ∉ Set.Ioo (0 : ℝ) (2 * (M : ℝ)) := fun h ↦ by
              rcases hx.mpr h with h' | h' <;> contradiction
            have hA : x ∉ idealA M := fun h ↦ he h.2.2
            have hB : x ∉ idealB M := fun h ↦ ho h.2.2
            rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem hB, Set.indicator_of_notMem hI]
            ring
      · have hA : x ∉ idealA M := fun h ↦ h1 h.2.1
        have hB : x ∉ idealB M := fun h ↦ h1 h.2.1
        rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem hB, Set.indicator_of_notMem h1]
        ring
    · have hA : x ∉ idealA M := fun h ↦ h0 h.1
      have hB : x ∉ idealB M := fun h ↦ h0 h.1
      rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem hB, Set.indicator_of_notMem h0]
      ring
  rw [Real.fourier_congr_ae hplus_ae, fourier_prod3]

lemma fourier_ideal_minus {M : ℕ} (ξ : Space) :
    𝓕 (((idealA M).indicator fun _ ↦ (1 : ℂ)) - ((idealB M).indicator fun _ ↦ (1 : ℂ))) ξ =
      𝓕 (indIoo 1) (ξ 0) * 𝓕 (indIoo 1) (ξ 1) * 𝓕 (wave M) (ξ 2) := by
  have hminus_eq : (((idealA M).indicator fun _ ↦ (1 : ℂ)) - ((idealB M).indicator fun _ ↦ (1 : ℂ))) =
      prod3 (indIoo 1) (indIoo 1) (wave M) := by
    ext x
    simp only [Pi.sub_apply, prod3, indIoo, wave]
    by_cases h0 : x 0 ∈ Set.Ioo (0 : ℝ) 1
    · by_cases h1 : x 1 ∈ Set.Ioo (0 : ℝ) 1
      · by_cases he : x 2 ∈ evenZ M
        · have hA : x ∈ idealA M := ⟨h0, h1, he⟩
          by_cases ho : x 2 ∈ oddZ M
          · have hB : x ∈ idealB M := ⟨h0, h1, ho⟩
            rw [Set.indicator_of_mem hA, Set.indicator_of_mem hB,
              Set.indicator_of_mem h0, Set.indicator_of_mem h1,
              Set.indicator_of_mem he, Set.indicator_of_mem ho]
            ring
          · have hB : x ∉ idealB M := fun h ↦ ho h.2.2
            rw [Set.indicator_of_mem hA, Set.indicator_of_notMem hB,
              Set.indicator_of_mem h0, Set.indicator_of_mem h1,
              Set.indicator_of_mem he, Set.indicator_of_notMem ho]
            ring
        · have hA : x ∉ idealA M := fun h ↦ he h.2.2
          by_cases ho : x 2 ∈ oddZ M
          · have hB : x ∈ idealB M := ⟨h0, h1, ho⟩
            rw [Set.indicator_of_notMem hA, Set.indicator_of_mem hB,
              Set.indicator_of_mem h0, Set.indicator_of_mem h1,
              Set.indicator_of_notMem he, Set.indicator_of_mem ho]
            ring
          · have hB : x ∉ idealB M := fun h ↦ ho h.2.2
            rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem hB,
              Set.indicator_of_mem h0, Set.indicator_of_mem h1,
              Set.indicator_of_notMem he, Set.indicator_of_notMem ho]
            ring
      · have hA : x ∉ idealA M := fun h ↦ h1 h.2.1
        have hB : x ∉ idealB M := fun h ↦ h1 h.2.1
        rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem hB, Set.indicator_of_notMem h1]
        ring
    · have hA : x ∉ idealA M := fun h ↦ h0 h.1
      have hB : x ∉ idealB M := fun h ↦ h0 h.1
      rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem hB, Set.indicator_of_notMem h0]
      ring
  rw [hminus_eq, fourier_prod3]

lemma ideal_defect1_bound {M : ℕ} (hM : 1 ≤ M) {R : ℝ} (hR : 1 ≤ R) :
    ∫ ξ : Space, ((ξ 2) ^ 2 / ‖ξ‖ ^ 2) *
      ‖𝓕 (((idealA M).indicator fun _ ↦ (1 : ℂ)) + ((idealB M).indicator fun _ ↦ (1 : ℂ))) ξ‖ ^ 2 ≤
      4 * (M : ℝ) / R + 2 * R ^ 2 / Real.pi ^ 2 + 2 * (M : ℝ) / R ^ 2 := by
  have hMpos : (0 : ℝ) < M := by positivity
  have hRpos : (0 : ℝ) < R := by linarith
  let fA : Space → ℂ := (idealA M).indicator fun _ ↦ (1 : ℂ)
  let fB : Space → ℂ := (idealB M).indicator fun _ ↦ (1 : ℂ)
  have hAf : volume (idealA M) < ∞ := by rw [volume_idealA hM]; exact ENNReal.ofReal_lt_top
  have hBf : volume (idealB M) < ∞ := by rw [volume_idealB hM]; exact ENNReal.ofReal_lt_top
  have hfA1 : Integrable fA := (integrableOn_const hAf.ne).integrable_indicator (measurableSet_idealA M)
  have hfB1 : Integrable fB := (integrableOn_const hBf.ne).integrable_indicator (measurableSet_idealB M)
  have hfA2 : MemLp fA 2 := memLp_indicator_const 2 (measurableSet_idealA M) 1 (Or.inr hAf.ne)
  have hfB2 : MemLp fB 2 := memLp_indicator_const 2 (measurableSet_idealB M) 1 (Or.inr hBf.ne)
  have h1sq : Integrable (fun u : ℝ ↦ ‖𝓕 (indIoo 1) u‖ ^ 2) :=
    (memLp_fourier (integrable_indIoo 1) (memLp_indIoo 1)).norm.integrable_sq
  have h2Msq : Integrable (fun u : ℝ ↦ ‖𝓕 (indIoo (2 * (M : ℝ))) u‖ ^ 2) :=
    (memLp_fourier (integrable_indIoo (2 * (M : ℝ))) (memLp_indIoo (2 * (M : ℝ)))).norm.integrable_sq
  have hFsq : ∀ ξ : Space, ‖𝓕 (fA + fB) ξ‖ ^ 2 =
      ‖𝓕 (indIoo 1) (ξ 0)‖ ^ 2 * ‖𝓕 (indIoo 1) (ξ 1)‖ ^ 2 *
        ‖𝓕 (indIoo (2 * (M : ℝ))) (ξ 2)‖ ^ 2 := by
    intro ξ; rw [fourier_ideal_plus hM]; simp [mul_pow]
  have hL2_plus : ∫ ξ : Space, ‖𝓕 (fA + fB) ξ‖ ^ 2 = 2 * (M : ℝ) := by
    simp_rw [hFsq]
    rw [integral_prod3_real (fun u ↦ ‖𝓕 (indIoo 1) u‖ ^ 2) (fun u ↦ ‖𝓕 (indIoo 1) u‖ ^ 2)
      (fun u ↦ ‖𝓕 (indIoo (2 * (M : ℝ))) u‖ ^ 2),
      integral_norm_sq_fourier_indIoo zero_lt_one,
      integral_norm_sq_fourier_indIoo (by positivity : (0 : ℝ) < 2 * M)]
    ring
  have hI1_int : Integrable (fun ξ : Space ↦ ((ξ 2) ^ 2 / ‖ξ‖ ^ 2) * ‖𝓕 (fA + fB) ξ‖ ^ 2) := by
    have hdom : Integrable (fun ξ : Space ↦ ‖𝓕 (fA + fB) ξ‖ ^ 2) :=
      (memLp_fourier (hfA1.add hfB1) (hfA2.add hfB2)).norm.integrable_sq
    refine hdom.mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
    · have h1 : Measurable (fun ξ : Space ↦ (ξ 2) ^ 2 / ‖ξ‖ ^ 2) := by fun_prop
      exact h1.aestronglyMeasurable.mul
        ((continuous_fourier_of_integrable (hfA1.add hfB1)).norm.pow 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      by_cases hξ : ξ = 0
      · subst hξ; simp
      · have hle : (ξ 2) ^ 2 / ‖ξ‖ ^ 2 ≤ 1 := by
          rw [div_le_one (by positivity : 0 < ‖ξ‖ ^ 2), norm_sq_space]
          nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
        nlinarith [sq_nonneg ‖𝓕 (fA + fB) ξ‖]
  let S0 : Set ℝ := {u : ℝ | |u| ≤ 1 / R}
  let S2 : Set ℝ := {u : ℝ | 1 / R ^ 2 ≤ |u|}
  have hS0 : MeasurableSet S0 := isClosed_le continuous_abs continuous_const |>.measurableSet
  have hS2 : MeasurableSet S2 := isClosed_le continuous_const continuous_abs |>.measurableSet
  let g0 : ℝ → ℝ := fun u ↦ Set.indicator S0 (fun _ ↦ (1 : ℝ)) u * ‖𝓕 (indIoo 1) u‖ ^ 2
  let g2 : ℝ → ℝ := fun u ↦ Set.indicator S2 (fun _ ↦ (1 : ℝ)) u * ‖𝓕 (indIoo (2 * (M : ℝ))) u‖ ^ 2
  have hg0 : Integrable g0 := by
    have : g0 = S0.indicator (fun u ↦ ‖𝓕 (indIoo 1) u‖ ^ 2) := by
      ext u; by_cases hu : u ∈ S0 <;> simp [g0, hu]
    rw [this]; exact h1sq.indicator hS0
  have hg2 : Integrable g2 := by
    have : g2 = S2.indicator (fun u ↦ ‖𝓕 (indIoo (2 * (M : ℝ))) u‖ ^ 2) := by
      ext u; by_cases hu : u ∈ S2 <;> simp [g2, hu]
    rw [this]; exact h2Msq.indicator hS2
  let T1 : Space → ℝ := fun ξ ↦ g0 (ξ 0) * ‖𝓕 (indIoo 1) (ξ 1)‖ ^ 2 * ‖𝓕 (indIoo (2 * (M : ℝ))) (ξ 2)‖ ^ 2
  let T2 : Space → ℝ := fun ξ ↦ ‖𝓕 (indIoo 1) (ξ 0)‖ ^ 2 * ‖𝓕 (indIoo 1) (ξ 1)‖ ^ 2 * g2 (ξ 2)
  let T3 : Space → ℝ := fun ξ ↦ (1 / R ^ 2) * ‖𝓕 (fA + fB) ξ‖ ^ 2
  have hT1 : Integrable T1 := integrable_prod3_real hg0 h1sq h2Msq
  have hT2 : Integrable T2 := integrable_prod3_real h1sq h1sq hg2
  have hT3 : Integrable T3 :=
    (memLp_fourier (hfA1.add hfB1) (hfA2.add hfB2)).norm.integrable_sq.const_mul _
  have hT12 : Integrable (fun ξ ↦ T1 ξ + T2 ξ) := hT1.add hT2
  have hT123 : Integrable (fun ξ ↦ T1 ξ + T2 ξ + T3 ξ) := hT12.add hT3
  have hpt : ∀ ξ : Space, ((ξ 2) ^ 2 / ‖ξ‖ ^ 2) * ‖𝓕 (fA + fB) ξ‖ ^ 2 ≤ T1 ξ + T2 ξ + T3 ξ := by
    intro ξ
    have hRHS : T1 ξ + T2 ξ + T3 ξ =
        (Set.indicator S0 (fun _ ↦ (1 : ℝ)) (ξ 0) + Set.indicator S2 (fun _ ↦ (1 : ℝ)) (ξ 2) +
          1 / R ^ 2) * ‖𝓕 (fA + fB) ξ‖ ^ 2 := by
      simp only [T1, T2, T3, g0, g2, hFsq]; ring
    rw [hRHS]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h1 : 0 ≤ Set.indicator S0 (fun _ ↦ (1 : ℝ)) (ξ 0) :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have h2 : 0 ≤ Set.indicator S2 (fun _ ↦ (1 : ℝ)) (ξ 2) :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hfrac_le1 : (ξ 2) ^ 2 / ‖ξ‖ ^ 2 ≤ 1 := by
      by_cases hξ : ξ = 0
      · subst hξ; simp
      · rw [div_le_one (by positivity : 0 < ‖ξ‖ ^ 2), norm_sq_space]
        nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
    by_cases hA : |ξ 0| ≤ 1 / R
    · rw [Set.indicator_of_mem (show ξ 0 ∈ S0 from hA)]
      linarith [div_pos one_pos (sq_pos_of_pos hRpos)]
    · by_cases hB : 1 / R ^ 2 ≤ |ξ 2|
      · rw [Set.indicator_of_mem (show ξ 2 ∈ S2 from hB)]
        linarith [div_pos one_pos (sq_pos_of_pos hRpos)]
      · push Not at hA hB
        have hx0_pos : 0 < (ξ 0) ^ 2 := by
          have : (1 / R) ^ 2 < |ξ 0| ^ 2 := by gcongr
          rw [sq_abs] at this; linarith [sq_pos_of_pos (div_pos one_pos hRpos)]
        have hnorm_ge : (ξ 0) ^ 2 ≤ ‖ξ‖ ^ 2 := by
          rw [norm_sq_space]; nlinarith [sq_nonneg (ξ 1), sq_nonneg (ξ 2)]
        have hratio : (ξ 2) ^ 2 / ‖ξ‖ ^ 2 ≤ 1 / R ^ 2 := by
          calc
            (ξ 2) ^ 2 / ‖ξ‖ ^ 2 ≤ (ξ 2) ^ 2 / (ξ 0) ^ 2 :=
              div_le_div_of_nonneg_left (sq_nonneg _) hx0_pos hnorm_ge
            _ ≤ (1 / R ^ 2) ^ 2 / (1 / R) ^ 2 := by
              have hnum : (ξ 2) ^ 2 ≤ (1 / R ^ 2) ^ 2 := by rw [← sq_abs (ξ 2)]; gcongr
              have hden : (1 / R) ^ 2 ≤ (ξ 0) ^ 2 := by rw [← sq_abs (ξ 0)]; gcongr
              exact div_le_div₀ (by positivity) hnum (by positivity) hden
            _ = 1 / R ^ 2 := by field_simp [hRpos.ne']
        linarith
  have hstep : ∫ ξ : Space, ((ξ 2) ^ 2 / ‖ξ‖ ^ 2) * ‖𝓕 (fA + fB) ξ‖ ^ 2 ≤
      (∫ ξ, T1 ξ) + (∫ ξ, T2 ξ) + (∫ ξ, T3 ξ) := by
    have hsplit : ∫ ξ : Space, (T1 ξ + T2 ξ + T3 ξ) = (∫ ξ, T1 ξ) + (∫ ξ, T2 ξ) + (∫ ξ, T3 ξ) := by
      rw [integral_add hT12 hT3, integral_add hT1 hT2]
    rw [← hsplit]
    exact integral_mono hI1_int hT123 hpt
  have hT1_le : ∫ ξ, T1 ξ ≤ 4 * (M : ℝ) / R := by
    have h1 : ∫ ξ, T1 ξ = (∫ u : ℝ, g0 u) * (∫ u : ℝ, ‖𝓕 (indIoo 1) u‖ ^ 2) *
        (∫ u : ℝ, ‖𝓕 (indIoo (2 * (M : ℝ))) u‖ ^ 2) :=
      integral_prod3_real g0 (fun u ↦ ‖𝓕 (indIoo 1) u‖ ^ 2) (fun u ↦ ‖𝓕 (indIoo (2 * (M : ℝ))) u‖ ^ 2)
    rw [h1, integral_norm_sq_fourier_indIoo zero_lt_one,
      integral_norm_sq_fourier_indIoo (by positivity : (0 : ℝ) < 2 * M)]
    have hsmall : ∫ u : ℝ, g0 u ≤ 2 * (1 / R) * (1 : ℝ) ^ 2 :=
      integral_fourier_indIoo_small_le zero_lt_one (div_pos one_pos hRpos)
    have hcalc : 2 * (1 / R) * (1 : ℝ) ^ 2 * 1 * (2 * (M : ℝ)) = 4 * (M : ℝ) / R := by ring
    nlinarith
  have hT2_le : ∫ ξ, T2 ξ ≤ 2 * R ^ 2 / Real.pi ^ 2 := by
    have h1 : ∫ ξ, T2 ξ = (∫ u : ℝ, ‖𝓕 (indIoo 1) u‖ ^ 2) * (∫ u : ℝ, ‖𝓕 (indIoo 1) u‖ ^ 2) *
        (∫ u : ℝ, g2 u) :=
      integral_prod3_real (fun u ↦ ‖𝓕 (indIoo 1) u‖ ^ 2) (fun u ↦ ‖𝓕 (indIoo 1) u‖ ^ 2) g2
    rw [h1, integral_norm_sq_fourier_indIoo zero_lt_one, one_mul, one_mul]
    have htail : ∫ u : ℝ, g2 u ≤ 2 / (Real.pi ^ 2 * (1 / R ^ 2)) :=
      integral_fourier_indIoo_tail_le (a := 2 * (M : ℝ)) (c := 1 / R ^ 2)
        (by positivity) (by positivity)
    refine htail.trans_eq ?_
    field_simp [Real.pi_ne_zero, hRpos.ne']
  have hT3_eq : ∫ ξ, T3 ξ = 2 * (M : ℝ) / R ^ 2 := by
    simp only [T3]
    rw [integral_const_mul, hL2_plus]; ring
  linarith

lemma ideal_defect2_bound {M : ℕ} (hM : 1 ≤ M) {R : ℝ} (hR : 1 ≤ R) :
    ∫ ξ : Space, (((ξ 0) ^ 2 + (ξ 1) ^ 2) / ‖ξ‖ ^ 2) *
      ‖𝓕 (((idealA M).indicator fun _ ↦ (1 : ℂ)) - ((idealB M).indicator fun _ ↦ (1 : ℂ))) ξ‖ ^ 2 ≤
      8 * (M : ℝ) / (Real.pi ^ 2 * R) + 8 * Real.pi ^ 2 * R ^ 6 + 4 * (M : ℝ) / R ^ 2 := by
  have hMpos : (0 : ℝ) < M := by positivity
  have hRpos : (0 : ℝ) < R := by linarith
  let fA : Space → ℂ := (idealA M).indicator fun _ ↦ (1 : ℂ)
  let fB : Space → ℂ := (idealB M).indicator fun _ ↦ (1 : ℂ)
  have hAf : volume (idealA M) < ∞ := by rw [volume_idealA hM]; exact ENNReal.ofReal_lt_top
  have hBf : volume (idealB M) < ∞ := by rw [volume_idealB hM]; exact ENNReal.ofReal_lt_top
  have hfA1 : Integrable fA := (integrableOn_const hAf.ne).integrable_indicator (measurableSet_idealA M)
  have hfB1 : Integrable fB := (integrableOn_const hBf.ne).integrable_indicator (measurableSet_idealB M)
  have hfA2 : MemLp fA 2 := memLp_indicator_const 2 (measurableSet_idealA M) 1 (Or.inr hAf.ne)
  have hfB2 : MemLp fB 2 := memLp_indicator_const 2 (measurableSet_idealB M) 1 (Or.inr hBf.ne)
  have h1sq : Integrable (fun u : ℝ ↦ ‖𝓕 (indIoo 1) u‖ ^ 2) :=
    (memLp_fourier (integrable_indIoo 1) (memLp_indIoo 1)).norm.integrable_sq
  have hwsq : Integrable (fun u : ℝ ↦ ‖𝓕 (wave M) u‖ ^ 2) :=
    (memLp_fourier (integrable_wave hM) (memLp_wave hM)).norm.integrable_sq
  have hFsq : ∀ ξ : Space, ‖𝓕 (fA - fB) ξ‖ ^ 2 =
      ‖𝓕 (indIoo 1) (ξ 0)‖ ^ 2 * ‖𝓕 (indIoo 1) (ξ 1)‖ ^ 2 * ‖𝓕 (wave M) (ξ 2)‖ ^ 2 := by
    intro ξ; rw [fourier_ideal_minus]; simp [mul_pow]
  have hL2_minus : ∫ ξ : Space, ‖𝓕 (fA - fB) ξ‖ ^ 2 = 2 * (M : ℝ) := by
    simp_rw [hFsq]
    rw [integral_prod3_real (fun u ↦ ‖𝓕 (indIoo 1) u‖ ^ 2) (fun u ↦ ‖𝓕 (indIoo 1) u‖ ^ 2)
      (fun u ↦ ‖𝓕 (wave M) u‖ ^ 2),
      integral_norm_sq_fourier_indIoo zero_lt_one, integral_norm_sq_fourier_wave hM]
    ring
  have hI2_int : Integrable (fun ξ : Space ↦
      (((ξ 0) ^ 2 + (ξ 1) ^ 2) / ‖ξ‖ ^ 2) * ‖𝓕 (fA - fB) ξ‖ ^ 2) := by
    have hdom : Integrable (fun ξ : Space ↦ ‖𝓕 (fA - fB) ξ‖ ^ 2) :=
      (memLp_fourier (hfA1.sub hfB1) (hfA2.sub hfB2)).norm.integrable_sq
    refine hdom.mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
    · have h1 : Measurable (fun ξ : Space ↦ ((ξ 0) ^ 2 + (ξ 1) ^ 2) / ‖ξ‖ ^ 2) := by fun_prop
      exact h1.aestronglyMeasurable.mul
        ((continuous_fourier_of_integrable (hfA1.sub hfB1)).norm.pow 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      by_cases hξ : ξ = 0
      · subst hξ; simp
      · have hle : ((ξ 0) ^ 2 + (ξ 1) ^ 2) / ‖ξ‖ ^ 2 ≤ 1 := by
          rw [div_le_one (by positivity : 0 < ‖ξ‖ ^ 2), norm_sq_space]
          nlinarith [sq_nonneg (ξ 2)]
        nlinarith [sq_nonneg ‖𝓕 (fA - fB) ξ‖]
  let U0 : Set ℝ := {u : ℝ | R ≤ |u|}
  let U2 : Set ℝ := {u : ℝ | |u| ≤ R ^ 2}
  have hU0 : MeasurableSet U0 := isClosed_le continuous_const continuous_abs |>.measurableSet
  have hU2 : MeasurableSet U2 := isClosed_le continuous_abs continuous_const |>.measurableSet
  let q0 : ℝ → ℝ := fun u ↦ Set.indicator U0 (fun _ ↦ (1 : ℝ)) u * ‖𝓕 (indIoo 1) u‖ ^ 2
  let q2 : ℝ → ℝ := fun u ↦ Set.indicator U2 (fun _ ↦ (1 : ℝ)) u * ‖𝓕 (wave M) u‖ ^ 2
  have hq0 : Integrable q0 := by
    have : q0 = U0.indicator (fun u ↦ ‖𝓕 (indIoo 1) u‖ ^ 2) := by
      ext u; by_cases hu : u ∈ U0 <;> simp [q0, hu]
    rw [this]; exact h1sq.indicator hU0
  have hq2 : Integrable q2 := by
    have : q2 = U2.indicator (fun u ↦ ‖𝓕 (wave M) u‖ ^ 2) := by
      ext u; by_cases hu : u ∈ U2 <;> simp [q2, hu]
    rw [this]; exact hwsq.indicator hU2
  let W0 : Space → ℝ := fun ξ ↦ q0 (ξ 0) * ‖𝓕 (indIoo 1) (ξ 1)‖ ^ 2 * ‖𝓕 (wave M) (ξ 2)‖ ^ 2
  let W1 : Space → ℝ := fun ξ ↦ ‖𝓕 (indIoo 1) (ξ 0)‖ ^ 2 * q0 (ξ 1) * ‖𝓕 (wave M) (ξ 2)‖ ^ 2
  let W2 : Space → ℝ := fun ξ ↦ ‖𝓕 (indIoo 1) (ξ 0)‖ ^ 2 * ‖𝓕 (indIoo 1) (ξ 1)‖ ^ 2 * q2 (ξ 2)
  let W3 : Space → ℝ := fun ξ ↦ (2 / R ^ 2) * ‖𝓕 (fA - fB) ξ‖ ^ 2
  have hW0 : Integrable W0 := integrable_prod3_real hq0 h1sq hwsq
  have hW1 : Integrable W1 := integrable_prod3_real h1sq hq0 hwsq
  have hW2 : Integrable W2 := integrable_prod3_real h1sq h1sq hq2
  have hW3 : Integrable W3 :=
    (memLp_fourier (hfA1.sub hfB1) (hfA2.sub hfB2)).norm.integrable_sq.const_mul _
  have hW01 : Integrable (fun ξ ↦ W0 ξ + W1 ξ) := hW0.add hW1
  have hW012 : Integrable (fun ξ ↦ W0 ξ + W1 ξ + W2 ξ) := hW01.add hW2
  have hW0123 : Integrable (fun ξ ↦ W0 ξ + W1 ξ + W2 ξ + W3 ξ) := hW012.add hW3
  have hpt : ∀ ξ : Space, (((ξ 0) ^ 2 + (ξ 1) ^ 2) / ‖ξ‖ ^ 2) * ‖𝓕 (fA - fB) ξ‖ ^ 2 ≤
      W0 ξ + W1 ξ + W2 ξ + W3 ξ := by
    intro ξ
    have hRHS : W0 ξ + W1 ξ + W2 ξ + W3 ξ =
        (Set.indicator U0 (fun _ ↦ (1 : ℝ)) (ξ 0) + Set.indicator U0 (fun _ ↦ (1 : ℝ)) (ξ 1) +
          Set.indicator U2 (fun _ ↦ (1 : ℝ)) (ξ 2) + 2 / R ^ 2) * ‖𝓕 (fA - fB) ξ‖ ^ 2 := by
      simp only [W0, W1, W2, W3, q0, q2, hFsq]; ring
    rw [hRHS]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h0nn : 0 ≤ Set.indicator U0 (fun _ ↦ (1 : ℝ)) (ξ 0) :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have h1nn : 0 ≤ Set.indicator U0 (fun _ ↦ (1 : ℝ)) (ξ 1) :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have h2nn : 0 ≤ Set.indicator U2 (fun _ ↦ (1 : ℝ)) (ξ 2) :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hfrac_le1 : ((ξ 0) ^ 2 + (ξ 1) ^ 2) / ‖ξ‖ ^ 2 ≤ 1 := by
      by_cases hξ : ξ = 0
      · subst hξ; simp
      · rw [div_le_one (by positivity : 0 < ‖ξ‖ ^ 2), norm_sq_space]
        nlinarith [sq_nonneg (ξ 2)]
    by_cases hc0 : R ≤ |ξ 0|
    · rw [Set.indicator_of_mem (show ξ 0 ∈ U0 from hc0)]
      linarith [div_pos two_pos (sq_pos_of_pos hRpos)]
    · by_cases hc1 : R ≤ |ξ 1|
      · rw [Set.indicator_of_mem (show ξ 1 ∈ U0 from hc1)]
        linarith [div_pos two_pos (sq_pos_of_pos hRpos)]
      · by_cases hc2 : |ξ 2| ≤ R ^ 2
        · rw [Set.indicator_of_mem (show ξ 2 ∈ U2 from hc2)]
          linarith [div_pos two_pos (sq_pos_of_pos hRpos)]
        · push Not at hc0 hc1 hc2
          have hx2_pos : 0 < (ξ 2) ^ 2 := by
            have : (R ^ 2) ^ 2 < |ξ 2| ^ 2 := by gcongr
            rw [sq_abs] at this; linarith [pow_pos hRpos 4]
          have hnorm_ge : (ξ 2) ^ 2 ≤ ‖ξ‖ ^ 2 := by
            rw [norm_sq_space]; nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
          have hratio : ((ξ 0) ^ 2 + (ξ 1) ^ 2) / ‖ξ‖ ^ 2 ≤ 2 / R ^ 2 := by
            have hnum : (ξ 0) ^ 2 + (ξ 1) ^ 2 ≤ 2 * R ^ 2 := by
              have a0 : (ξ 0) ^ 2 ≤ R ^ 2 := by rw [← sq_abs (ξ 0)]; gcongr
              have a1 : (ξ 1) ^ 2 ≤ R ^ 2 := by rw [← sq_abs (ξ 1)]; gcongr
              linarith
            have hden : (R ^ 2) ^ 2 ≤ (ξ 2) ^ 2 := by rw [← sq_abs (ξ 2)]; gcongr
            calc
              ((ξ 0) ^ 2 + (ξ 1) ^ 2) / ‖ξ‖ ^ 2
                ≤ ((ξ 0) ^ 2 + (ξ 1) ^ 2) / (ξ 2) ^ 2 :=
                  div_le_div_of_nonneg_left (by positivity) hx2_pos hnorm_ge
              _ ≤ (2 * R ^ 2) / (R ^ 2) ^ 2 :=
                  div_le_div₀ (by positivity) hnum (by positivity) hden
              _ = 2 / R ^ 2 := by field_simp [hRpos.ne']
          linarith
  have hstep : ∫ ξ : Space, (((ξ 0) ^ 2 + (ξ 1) ^ 2) / ‖ξ‖ ^ 2) * ‖𝓕 (fA - fB) ξ‖ ^ 2 ≤
      (∫ ξ, W0 ξ) + (∫ ξ, W1 ξ) + (∫ ξ, W2 ξ) + (∫ ξ, W3 ξ) := by
    have hsplit : ∫ ξ : Space, (W0 ξ + W1 ξ + W2 ξ + W3 ξ) =
        (∫ ξ, W0 ξ) + (∫ ξ, W1 ξ) + (∫ ξ, W2 ξ) + (∫ ξ, W3 ξ) := by
      rw [integral_add hW012 hW3, integral_add hW01 hW2, integral_add hW0 hW1]
    rw [← hsplit]
    exact integral_mono hI2_int hW0123 hpt
  have hW0_le : ∫ ξ, W0 ξ ≤ 4 * (M : ℝ) / (Real.pi ^ 2 * R) := by
    have h1 : ∫ ξ, W0 ξ = (∫ u : ℝ, q0 u) * (∫ u : ℝ, ‖𝓕 (indIoo 1) u‖ ^ 2) *
        (∫ u : ℝ, ‖𝓕 (wave M) u‖ ^ 2) :=
      integral_prod3_real q0 (fun u ↦ ‖𝓕 (indIoo 1) u‖ ^ 2) (fun u ↦ ‖𝓕 (wave M) u‖ ^ 2)
    rw [h1, integral_norm_sq_fourier_indIoo zero_lt_one, integral_norm_sq_fourier_wave hM]
    have htail : ∫ u : ℝ, q0 u ≤ 2 / (Real.pi ^ 2 * R) :=
      integral_fourier_indIoo_tail_le zero_lt_one hRpos
    have : 2 / (Real.pi ^ 2 * R) * 1 * (2 * (M : ℝ)) = 4 * (M : ℝ) / (Real.pi ^ 2 * R) := by ring
    nlinarith
  have hW1_le : ∫ ξ, W1 ξ ≤ 4 * (M : ℝ) / (Real.pi ^ 2 * R) := by
    have h1 : ∫ ξ, W1 ξ = (∫ u : ℝ, ‖𝓕 (indIoo 1) u‖ ^ 2) * (∫ u : ℝ, q0 u) *
        (∫ u : ℝ, ‖𝓕 (wave M) u‖ ^ 2) :=
      integral_prod3_real (fun u ↦ ‖𝓕 (indIoo 1) u‖ ^ 2) q0 (fun u ↦ ‖𝓕 (wave M) u‖ ^ 2)
    rw [h1, integral_norm_sq_fourier_indIoo zero_lt_one, integral_norm_sq_fourier_wave hM]
    have htail : ∫ u : ℝ, q0 u ≤ 2 / (Real.pi ^ 2 * R) :=
      integral_fourier_indIoo_tail_le zero_lt_one hRpos
    have : 1 * (2 / (Real.pi ^ 2 * R)) * (2 * (M : ℝ)) = 4 * (M : ℝ) / (Real.pi ^ 2 * R) := by ring
    nlinarith
  have hW2_le : ∫ ξ, W2 ξ ≤ 8 * Real.pi ^ 2 * R ^ 6 := by
    have h1 : ∫ ξ, W2 ξ = (∫ u : ℝ, ‖𝓕 (indIoo 1) u‖ ^ 2) * (∫ u : ℝ, ‖𝓕 (indIoo 1) u‖ ^ 2) *
        (∫ u : ℝ, q2 u) :=
      integral_prod3_real (fun u ↦ ‖𝓕 (indIoo 1) u‖ ^ 2) (fun u ↦ ‖𝓕 (indIoo 1) u‖ ^ 2) q2
    rw [h1, integral_norm_sq_fourier_indIoo zero_lt_one, one_mul, one_mul]
    have hsm : ∫ u : ℝ, q2 u ≤ 8 * Real.pi ^ 2 * (R ^ 2) ^ 3 :=
      integral_fourier_wave_small_le hM (sq_pos_of_pos hRpos)
    refine hsm.trans_eq ?_; ring
  have hW3_eq : ∫ ξ, W3 ξ = 4 * (M : ℝ) / R ^ 2 := by
    simp only [W3]
    rw [integral_const_mul, hL2_minus]; ring
  have h44 : 4 * (M : ℝ) / (Real.pi ^ 2 * R) + 4 * (M : ℝ) / (Real.pi ^ 2 * R) =
      8 * (M : ℝ) / (Real.pi ^ 2 * R) := by ring
  linarith

lemma quadForm_ideal_lower {M : ℕ} (hM : 1 ≤ M) {R : ℝ} (hR : 1 ≤ R) :
    2 * Real.pi * (M : ℝ) -
      quadForm ((idealA M).indicator fun _ ↦ (1 : ℂ)) ((idealB M).indicator fun _ ↦ (1 : ℂ)) ≤
      2 * Real.pi * (M : ℝ) * (4 / R + 3 / R ^ 2 + 50 * R ^ 6 / (M : ℝ)) := by
  have hMpos : (0 : ℝ) < M := by positivity
  have hRpos : (0 : ℝ) < R := by linarith
  let fA : Space → ℂ := (idealA M).indicator fun _ ↦ (1 : ℂ)
  let fB : Space → ℂ := (idealB M).indicator fun _ ↦ (1 : ℂ)
  have hAf : volume (idealA M) < ∞ := by rw [volume_idealA hM]; exact ENNReal.ofReal_lt_top
  have hBf : volume (idealB M) < ∞ := by rw [volume_idealB hM]; exact ENNReal.ofReal_lt_top
  have hfA1 : Integrable fA := (integrableOn_const hAf.ne).integrable_indicator (measurableSet_idealA M)
  have hfB1 : Integrable fB := (integrableOn_const hBf.ne).integrable_indicator (measurableSet_idealB M)
  have hfA2 : MemLp fA 2 := memLp_indicator_const 2 (measurableSet_idealA M) 1 (Or.inr hAf.ne)
  have hfB2 : MemLp fB 2 := memLp_indicator_const 2 (measurableSet_idealB M) 1 (Or.inr hBf.ne)
  have hL2_plus : ∫ ξ : Space, ‖𝓕 (fA + fB) ξ‖ ^ 2 = 2 * (M : ℝ) := by
    have hFsq : ∀ ξ : Space, ‖𝓕 (fA + fB) ξ‖ ^ 2 =
        ‖𝓕 (indIoo 1) (ξ 0)‖ ^ 2 * ‖𝓕 (indIoo 1) (ξ 1)‖ ^ 2 *
          ‖𝓕 (indIoo (2 * (M : ℝ))) (ξ 2)‖ ^ 2 := by
      intro ξ; rw [fourier_ideal_plus hM]; simp [mul_pow]
    simp_rw [hFsq]
    rw [integral_prod3_real (fun u ↦ ‖𝓕 (indIoo 1) u‖ ^ 2) (fun u ↦ ‖𝓕 (indIoo 1) u‖ ^ 2)
      (fun u ↦ ‖𝓕 (indIoo (2 * (M : ℝ))) u‖ ^ 2),
      integral_norm_sq_fourier_indIoo zero_lt_one,
      integral_norm_sq_fourier_indIoo (by positivity : (0 : ℝ) < 2 * M)]
    ring
  have hL2_minus : ∫ ξ : Space, ‖𝓕 (fA - fB) ξ‖ ^ 2 = 2 * (M : ℝ) := by
    have hFsq : ∀ ξ : Space, ‖𝓕 (fA - fB) ξ‖ ^ 2 =
        ‖𝓕 (indIoo 1) (ξ 0)‖ ^ 2 * ‖𝓕 (indIoo 1) (ξ 1)‖ ^ 2 * ‖𝓕 (wave M) (ξ 2)‖ ^ 2 := by
      intro ξ; rw [fourier_ideal_minus]; simp [mul_pow]
    simp_rw [hFsq]
    rw [integral_prod3_real (fun u ↦ ‖𝓕 (indIoo 1) u‖ ^ 2) (fun u ↦ ‖𝓕 (indIoo 1) u‖ ^ 2)
      (fun u ↦ ‖𝓕 (wave M) u‖ ^ 2),
      integral_norm_sq_fourier_indIoo zero_lt_one, integral_norm_sq_fourier_wave hM]
    ring
  have hpol := quadForm_polarization hfA1 hfA2 hfB1 hfB2
  have hterm1 : 2 * Real.pi * (2 * (M : ℝ)) - ∫ ξ : Space, mult ξ * ‖𝓕 (fA + fB) ξ‖ ^ 2 =
      4 * Real.pi * ∫ ξ : Space, ((ξ 2) ^ 2 / ‖ξ‖ ^ 2) * ‖𝓕 (fA + fB) ξ‖ ^ 2 := by
    have h1 : 2 * Real.pi * (2 * (M : ℝ)) = ∫ ξ : Space, (2 * Real.pi) * ‖𝓕 (fA + fB) ξ‖ ^ 2 := by
      rw [integral_const_mul, hL2_plus]
    have hmult_int : Integrable (fun ξ : Space ↦ mult ξ * ‖𝓕 (fA + fB) ξ‖ ^ 2) := by
      have hdom : Integrable (fun ξ : Space ↦ (2 * Real.pi) * ‖𝓕 (fA + fB) ξ‖ ^ 2) :=
        (memLp_fourier (hfA1.add hfB1) (hfA2.add hfB2)).norm.integrable_sq.const_mul _
      refine hdom.mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
      · exact measurable_mult.aestronglyMeasurable.mul
          ((continuous_fourier_of_integrable (hfA1.add hfB1)).norm.pow 2).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖𝓕 (fA + fB) ξ‖)]
        gcongr; exact abs_mult_le ξ
    rw [h1, ← integral_sub
      ((memLp_fourier (hfA1.add hfB1) (hfA2.add hfB2)).norm.integrable_sq.const_mul _) hmult_int,
      ← integral_const_mul]
    congr 1; ext ξ; unfold mult; ring
  have hterm2 : 2 * Real.pi * (2 * (M : ℝ)) + ∫ ξ : Space, mult ξ * ‖𝓕 (fA - fB) ξ‖ ^ 2 =
      4 * Real.pi * ∫ ξ : Space, (((ξ 0) ^ 2 + (ξ 1) ^ 2) / ‖ξ‖ ^ 2) * ‖𝓕 (fA - fB) ξ‖ ^ 2 := by
    have h1 : 2 * Real.pi * (2 * (M : ℝ)) = ∫ ξ : Space, (2 * Real.pi) * ‖𝓕 (fA - fB) ξ‖ ^ 2 := by
      rw [integral_const_mul, hL2_minus]
    have hmult_int : Integrable (fun ξ : Space ↦ mult ξ * ‖𝓕 (fA - fB) ξ‖ ^ 2) := by
      have hdom : Integrable (fun ξ : Space ↦ (2 * Real.pi) * ‖𝓕 (fA - fB) ξ‖ ^ 2) :=
        (memLp_fourier (hfA1.sub hfB1) (hfA2.sub hfB2)).norm.integrable_sq.const_mul _
      refine hdom.mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
      · exact measurable_mult.aestronglyMeasurable.mul
          ((continuous_fourier_of_integrable (hfA1.sub hfB1)).norm.pow 2).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖𝓕 (fA - fB) ξ‖)]
        gcongr; exact abs_mult_le ξ
    rw [h1, ← integral_add
      ((memLp_fourier (hfA1.sub hfB1) (hfA2.sub hfB2)).norm.integrable_sq.const_mul _) hmult_int,
      ← integral_const_mul]
    apply integral_congr_ae
    have hne0 : ∀ᵐ ξ : Space ∂volume, ξ ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne0] with ξ hξ
    have hnz : ‖ξ‖ ^ 2 ≠ 0 := by positivity
    unfold mult
    have hsplit : (ξ 0) ^ 2 + (ξ 1) ^ 2 = ‖ξ‖ ^ 2 - (ξ 2) ^ 2 := by
      rw [norm_sq_space]; ring
    rw [hsplit]
    field_simp [hnz]
    ring
  have hdiff_eq : 2 * Real.pi * (M : ℝ) - quadForm fA fB =
      Real.pi * ((∫ ξ : Space, ((ξ 2) ^ 2 / ‖ξ‖ ^ 2) * ‖𝓕 (fA + fB) ξ‖ ^ 2) +
        (∫ ξ : Space, (((ξ 0) ^ 2 + (ξ 1) ^ 2) / ‖ξ‖ ^ 2) * ‖𝓕 (fA - fB) ξ‖ ^ 2)) := by
    linarith
  have hI1_bound : ∫ ξ : Space, ((ξ 2) ^ 2 / ‖ξ‖ ^ 2) * ‖𝓕 (fA + fB) ξ‖ ^ 2 ≤
      4 * (M : ℝ) / R + 2 * R ^ 2 / Real.pi ^ 2 + 2 * (M : ℝ) / R ^ 2 :=
    ideal_defect1_bound hM hR
  have hI2_bound : ∫ ξ : Space, (((ξ 0) ^ 2 + (ξ 1) ^ 2) / ‖ξ‖ ^ 2) * ‖𝓕 (fA - fB) ξ‖ ^ 2 ≤
      8 * (M : ℝ) / (Real.pi ^ 2 * R) + 8 * Real.pi ^ 2 * R ^ 6 + 4 * (M : ℝ) / R ^ 2 :=
    ideal_defect2_bound hM hR
  rw [hdiff_eq]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hpi2_ge : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hpi2_le : Real.pi ^ 2 < (10 : ℝ) := by nlinarith
  have h8pi2 : 8 * (M : ℝ) / (Real.pi ^ 2 * R) ≤ 4 * (M : ℝ) / R := by
    rw [div_le_div_iff₀ (by positivity) hRpos]
    nlinarith [mul_pos hMpos hRpos]
  have h2R2 : 2 * R ^ 2 / Real.pi ^ 2 ≤ R ^ 6 := by
    have hR26 : R ^ 2 ≤ R ^ 6 := by
      have h1 : 1 ≤ R ^ 4 := one_le_pow₀ hR
      nlinarith [sq_nonneg R]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h8pi2R6 : 8 * Real.pi ^ 2 * R ^ 6 ≤ 80 * R ^ 6 := by
    nlinarith [pow_pos hRpos 6]
  have hsum : (∫ ξ : Space, ((ξ 2) ^ 2 / ‖ξ‖ ^ 2) * ‖𝓕 (fA + fB) ξ‖ ^ 2) +
      (∫ ξ : Space, (((ξ 0) ^ 2 + (ξ 1) ^ 2) / ‖ξ‖ ^ 2) * ‖𝓕 (fA - fB) ξ‖ ^ 2) ≤
      2 * (M : ℝ) * (4 / R + 3 / R ^ 2 + 50 * R ^ 6 / (M : ℝ)) := by
    have hrhs : 2 * (M : ℝ) * (4 / R + 3 / R ^ 2 + 50 * R ^ 6 / (M : ℝ)) =
        (4 * (M : ℝ) / R + 4 * (M : ℝ) / R) + (2 * (M : ℝ) / R ^ 2 + 4 * (M : ℝ) / R ^ 2) +
          100 * R ^ 6 := by
      field_simp [hMpos.ne', hRpos.ne']; ring
    rw [hrhs]
    linarith [pow_pos hRpos 6]
  nlinarith [Real.pi_pos]

/-! #### 4D: Open, connected, equal-volume, separated approximation -/

def slab (M : ℕ) (η : ℝ) (k : Fin (M ^ 2)) : Set Space :=
  box3 (Set.Ioo (2 * η) 1) (Set.Ioo 0 1)
    (Set.Ioo ((2 * (k : ℕ) : ℝ) / (M : ℝ) + η) ((2 * (k : ℕ) + 1 : ℝ) / (M : ℝ) - η))

def tube (M : ℕ) (η : ℝ) : Set Space :=
  box3 (Set.Ioo (1 - η) (1 + η)) (Set.Ioo 0 1)
    (Set.Ioo η (2 * (M : ℝ) - 1 / (M : ℝ) - η))

def approxA (M : ℕ) (η : ℝ) : Set Space :=
  tube M η ∪ ⋃ k : Fin (M ^ 2), slab M η k

noncomputable def flipLin : Space ≃ₗᵢ[ℝ] Space :=
  { toFun := fun x ↦ WithLp.toLp 2 ![-x 0, x 1, -x 2]
    invFun := fun x ↦ WithLp.toLp 2 ![-x 0, x 1, -x 2]
    left_inv := by
      intro x; ext i; fin_cases i <;> simp
    right_inv := by
      intro x; ext i; fin_cases i <;> simp
    map_add' := by
      intro x y; ext i; fin_cases i <;> simp <;> ring
    map_smul' := by
      intro c x; ext i; fin_cases i <;> simp
    norm_map' := by
      intro x
      change ‖(WithLp.toLp 2 ![-x 0, x 1, -x 2] : Space)‖ = ‖x‖
      have hsq : ‖(WithLp.toLp 2 ![-x 0, x 1, -x 2] : Space)‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_sq_space, norm_sq_space]
        simp
      nlinarith [norm_nonneg (WithLp.toLp 2 ![-x 0, x 1, -x 2] : Space), norm_nonneg x] }

noncomputable def flipShift (M : ℕ) : Space :=
  WithLp.toLp 2 ![1, 0, 2 * (M : ℝ)]

noncomputable def flipIso (M : ℕ) (x : Space) : Space :=
  flipShift M + flipLin x

lemma flipIso_apply (M : ℕ) (x : Space) :
    (flipIso M x) 0 = 1 - x 0 ∧ (flipIso M x) 1 = x 1 ∧ (flipIso M x) 2 = 2 * (M : ℝ) - x 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [flipIso, flipShift, flipLin, sub_eq_add_neg]

lemma flipIso_invol (M : ℕ) (x : Space) : flipIso M (flipIso M x) = x := by
  ext i
  have h1 := flipIso_apply M x
  have h2 := flipIso_apply M (flipIso M x)
  fin_cases i
  · change (flipIso M (flipIso M x)) 0 = x 0; linarith [h1.1, h2.1]
  · change (flipIso M (flipIso M x)) 1 = x 1; linarith [h1.2.1, h2.2.1]
  · change (flipIso M (flipIso M x)) 2 = x 2; linarith [h1.2.2, h2.2.2]

lemma flipIso_measurePreserving (M : ℕ) : MeasurePreserving (flipIso M) volume volume :=
  (measurePreserving_add_left volume (flipShift M)).comp flipLin.measurePreserving

lemma flipIso_isometry (M : ℕ) : Isometry (flipIso M) :=
  (isometry_add_left (flipShift M)).comp flipLin.isometry

noncomputable def flipHomeo (M : ℕ) : Space ≃ₜ Space where
  toFun := flipIso M
  invFun := flipIso M
  left_inv := flipIso_invol M
  right_inv := flipIso_invol M
  continuous_toFun := (flipIso_isometry M).continuous
  continuous_invFun := (flipIso_isometry M).continuous

def approxB (M : ℕ) (η : ℝ) : Set Space :=
  flipIso M '' approxA M η

lemma flipIso_idealA_eq_idealB {M : ℕ} (hM : 1 ≤ M) :
    flipIso M '' idealA M = idealB M := by
  have hMpos : (0 : ℝ) < M := by positivity
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hf := flipIso_apply M x
    rcases hx with ⟨⟨hx0a, hx0b⟩, ⟨hx1a, hx1b⟩, hx2⟩
    refine ⟨⟨by linarith [hf.1], by linarith [hf.1]⟩,
      ⟨by linarith [hf.2.1], by linarith [hf.2.1]⟩, ?_⟩
    simp only [evenZ, Set.mem_iUnion, Set.mem_Ioo] at hx2
    rcases hx2 with ⟨k, hk1, hk2⟩
    simp only [oddZ, Set.mem_iUnion, Set.mem_Ioo]
    let j : Fin (M ^ 2) := ⟨M ^ 2 - 1 - k.val, by omega⟩
    refine ⟨j, ?_, ?_⟩
    · rw [hf.2.2]
      have hcast : (2 * (j : ℕ) + 1 : ℝ) = 2 * (M : ℝ) ^ 2 - (2 * (k : ℕ) + 1) := by
        have hN : 2 * (M ^ 2 - 1 - k.val) + 1 + (2 * k.val + 1) = 2 * M ^ 2 := by omega
        have hR : ((2 * (M ^ 2 - 1 - k.val) + 1 + (2 * k.val + 1) : ℕ) : ℝ) = ((2 * M ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast hN
        simp only [j]
        push_cast at hR ⊢
        linarith
      rw [hcast]
      have : (2 * (M : ℝ) ^ 2 - (2 * (k : ℕ) + 1)) / (M : ℝ) =
          2 * (M : ℝ) - (2 * (k : ℕ) + 1 : ℝ) / (M : ℝ) := by
        field_simp [hMpos.ne']
      linarith
    · rw [hf.2.2]
      have hcast : (2 * (j : ℕ) + 2 : ℝ) = 2 * (M : ℝ) ^ 2 - 2 * (k : ℕ) := by
        have hN : 2 * (M ^ 2 - 1 - k.val) + 2 + 2 * k.val = 2 * M ^ 2 := by omega
        have hR : ((2 * (M ^ 2 - 1 - k.val) + 2 + 2 * k.val : ℕ) : ℝ) = ((2 * M ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast hN
        simp only [j]
        push_cast at hR ⊢
        linarith
      rw [hcast]
      have : (2 * (M : ℝ) ^ 2 - 2 * (k : ℕ)) / (M : ℝ) =
          2 * (M : ℝ) - (2 * (k : ℕ) : ℝ) / (M : ℝ) := by
        field_simp [hMpos.ne']
      linarith
  · intro hy
    refine ⟨flipIso M y, ?_, flipIso_invol M y⟩
    have hf := flipIso_apply M y
    rcases hy with ⟨⟨hy0a, hy0b⟩, ⟨hy1a, hy1b⟩, hy2⟩
    refine ⟨⟨by linarith [hf.1], by linarith [hf.1]⟩,
      ⟨by linarith [hf.2.1], by linarith [hf.2.1]⟩, ?_⟩
    simp only [oddZ, Set.mem_iUnion, Set.mem_Ioo] at hy2
    rcases hy2 with ⟨j, hj1, hj2⟩
    simp only [evenZ, Set.mem_iUnion, Set.mem_Ioo]
    let k : Fin (M ^ 2) := ⟨M ^ 2 - 1 - j.val, by omega⟩
    refine ⟨k, ?_, ?_⟩
    · rw [hf.2.2]
      have hcast : (2 * (k : ℕ) : ℝ) = 2 * (M : ℝ) ^ 2 - (2 * (j : ℕ) + 2) := by
        have hN : 2 * (M ^ 2 - 1 - j.val) + (2 * j.val + 2) = 2 * M ^ 2 := by omega
        have hR : ((2 * (M ^ 2 - 1 - j.val) + (2 * j.val + 2) : ℕ) : ℝ) = ((2 * M ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast hN
        simp only [k]
        push_cast at hR ⊢
        linarith
      rw [hcast]
      have : (2 * (M : ℝ) ^ 2 - (2 * (j : ℕ) + 2)) / (M : ℝ) =
          2 * (M : ℝ) - (2 * (j : ℕ) + 2 : ℝ) / (M : ℝ) := by
        field_simp [hMpos.ne']
      linarith
    · rw [hf.2.2]
      have hcast : (2 * (k : ℕ) + 1 : ℝ) = 2 * (M : ℝ) ^ 2 - (2 * (j : ℕ) + 1) := by
        have hN : 2 * (M ^ 2 - 1 - j.val) + 1 + (2 * j.val + 1) = 2 * M ^ 2 := by omega
        have hR : ((2 * (M ^ 2 - 1 - j.val) + 1 + (2 * j.val + 1) : ℕ) : ℝ) = ((2 * M ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast hN
        simp only [k]
        push_cast at hR ⊢
        linarith
      rw [hcast]
      have : (2 * (M : ℝ) ^ 2 - (2 * (j : ℕ) + 1)) / (M : ℝ) =
          2 * (M : ℝ) - (2 * (j : ℕ) + 1 : ℝ) / (M : ℝ) := by
        field_simp [hMpos.ne']
      linarith

lemma admissible_approx {M : ℕ} (hM : 1 ≤ M) {η : ℝ} (hη0 : 0 < η) (hη : η < 1 / (4 * (M : ℝ))) :
    Admissible (approxA M η) (approxB M η) := by
  have hMpos : (0 : ℝ) < M := by positivity
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hη14 : η < 1 / 4 := lt_of_lt_of_le hη (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]; linarith)
  have hη12M : η < 1 / (2 * (M : ℝ)) := lt_trans hη (by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith)
  have hAo : IsOpen (approxA M η) := by
    refine (isOpen_box3 isOpen_Ioo isOpen_Ioo isOpen_Ioo).union ?_
    exact isOpen_iUnion fun _ ↦ isOpen_box3 isOpen_Ioo isOpen_Ioo isOpen_Ioo
  have hBo : IsOpen (approxB M η) :=
    (flipHomeo M).isOpenMap _ hAo
  let p0 : Space := WithLp.toLp 2 ![1, 1 / 2, 1 / (2 * (M : ℝ))]
  have hp0_tube : p0 ∈ tube M η := by
    refine ⟨⟨by simp [p0]; linarith, by simp [p0]; linarith⟩,
      ⟨by simp [p0], by simp [p0]; norm_num⟩, ⟨?_, ?_⟩⟩
    · change η < 1 / (2 * (M : ℝ)); exact hη12M
    · change 1 / (2 * (M : ℝ)) < 2 * (M : ℝ) - 1 / (M : ℝ) - η
      have h2 : 1 / (2 * (M : ℝ)) + 1 / (M : ℝ) = 3 / (2 * (M : ℝ)) := by
        field_simp [hMpos.ne']; ring
      have h3 : 3 / (2 * (M : ℝ)) + 1 / (4 * (M : ℝ)) = 7 / (4 * (M : ℝ)) := by
        field_simp [hMpos.ne']; ring
      have h4 : 7 / (4 * (M : ℝ)) < 2 * (M : ℝ) := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith
      linarith
  have hAc : IsConnected (approxA M η) := by
    have hTube_pc : IsPreconnected (tube M η) := (convex_box3_Ioo _ _ _ _ _ _).isPreconnected
    have hunion : approxA M η = ⋃ k : Fin (M ^ 2), (tube M η ∪ slab M η k) := by
      unfold approxA
      ext x
      simp only [Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro (ht | ⟨k, hk⟩)
        · exact ⟨⟨0, by positivity⟩, Or.inl ht⟩
        · exact ⟨k, Or.inr hk⟩
      · rintro ⟨k, ht | hk⟩
        · exact Or.inl ht
        · exact Or.inr ⟨k, hk⟩
    rw [hunion]
    refine ⟨⟨p0, Set.mem_iUnion.mpr ⟨⟨0, by positivity⟩, Or.inl hp0_tube⟩⟩, ?_⟩
    rw [← Set.sUnion_range]
    refine isPreconnected_sUnion p0 _ ?_ ?_
    · rintro _ ⟨k, rfl⟩
      exact Or.inl hp0_tube
    · rintro _ ⟨k, rfl⟩
      let pk : Space := WithLp.toLp 2 ![1 - η / 2, 1 / 2, (2 * (k : ℕ) + 1 / 2 : ℝ) / (M : ℝ)]
      have hpk_tube : pk ∈ tube M η := by
        refine ⟨⟨by simp [pk]; linarith, by simp [pk]; linarith⟩,
          ⟨by simp [pk], by simp [pk]; norm_num⟩, ⟨?_, ?_⟩⟩
        · change η < (2 * (k : ℕ) + 1 / 2 : ℝ) / (M : ℝ)
          have : 1 / (2 * (M : ℝ)) ≤ (2 * (k : ℕ) + 1 / 2 : ℝ) / (M : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hMpos]; nlinarith
          linarith
        · change (2 * (k : ℕ) + 1 / 2 : ℝ) / (M : ℝ) < 2 * (M : ℝ) - 1 / (M : ℝ) - η
          have hk_le : (k : ℕ) + 1 ≤ M ^ 2 := k.isLt
          have hk_leR : ((k : ℕ) : ℝ) + 1 ≤ (M : ℝ) ^ 2 := by exact_mod_cast hk_le
          have h1 : (2 * (k : ℕ) + 1 / 2 : ℝ) / (M : ℝ) ≤ 2 * (M : ℝ) - 3 / (2 * (M : ℝ)) := by
            rw [le_sub_iff_add_le, div_add_div _ _ hMpos.ne' (by positivity),
              div_le_iff₀ (by positivity)]
            nlinarith
          have h2 : 1 / (M : ℝ) + η < 3 / (2 * (M : ℝ)) := by
            have : 3 / (2 * (M : ℝ)) - 1 / (M : ℝ) = 1 / (2 * (M : ℝ)) := by
              field_simp [hMpos.ne']; ring
            linarith
          linarith
      have hpk_slab : pk ∈ slab M η k := by
        refine ⟨⟨by simp [pk]; linarith, by simp [pk]; linarith⟩,
          ⟨by simp [pk], by simp [pk]; norm_num⟩, ⟨?_, ?_⟩⟩
        · change (2 * (k : ℕ) : ℝ) / (M : ℝ) + η < (2 * (k : ℕ) + 1 / 2 : ℝ) / (M : ℝ)
          have : (2 * (k : ℕ) + 1 / 2 : ℝ) / (M : ℝ) - (2 * (k : ℕ) : ℝ) / (M : ℝ) =
              1 / (2 * (M : ℝ)) := by field_simp [hMpos.ne']; ring
          linarith
        · change (2 * (k : ℕ) + 1 / 2 : ℝ) / (M : ℝ) < (2 * (k : ℕ) + 1 : ℝ) / (M : ℝ) - η
          have : (2 * (k : ℕ) + 1 : ℝ) / (M : ℝ) - (2 * (k : ℕ) + 1 / 2 : ℝ) / (M : ℝ) =
              1 / (2 * (M : ℝ)) := by field_simp [hMpos.ne']; ring
          linarith
      exact hTube_pc.union pk hpk_tube hpk_slab (convex_box3_Ioo _ _ _ _ _ _).isPreconnected
  have hBc : IsConnected (approxB M η) :=
    hAc.image (flipIso M) (flipIso_isometry M).continuous.continuousOn
  have hApos : 0 < volume (approxA M η) :=
    hAo.measure_pos volume ⟨p0, Or.inl hp0_tube⟩
  have hAfin : volume (approxA M η) < ∞ := by
    have hsub : approxA M η ⊆ box3 (Set.Ioo (-1) 2) (Set.Ioo 0 1) (Set.Ioo 0 (2 * (M : ℝ))) := by
      intro x hx
      rcases hx with ht | hs
      · rcases ht with ⟨⟨hx0a, hx0b⟩, hx1, ⟨hx2a, hx2b⟩⟩
        refine ⟨⟨by linarith, by linarith⟩, hx1, ⟨by linarith, ?_⟩⟩
        have : (0 : ℝ) < 1 / (M : ℝ) := by positivity
        linarith
      · simp only [Set.mem_iUnion] at hs
        rcases hs with ⟨k, ⟨hx0a, hx0b⟩, hx1, ⟨hx2a, hx2b⟩⟩
        refine ⟨⟨by linarith, by linarith⟩, hx1, ⟨lt_of_le_of_lt (by positivity) hx2a, ?_⟩⟩
        have hk_le : 2 * (k : ℕ) + 1 ≤ 2 * M ^ 2 := by omega
        have hk_leR : (2 * (k : ℕ) + 1 : ℝ) ≤ 2 * (M : ℝ) ^ 2 := by exact_mod_cast hk_le
        have hdiv : (2 * (k : ℕ) + 1 : ℝ) / (M : ℝ) ≤ 2 * (M : ℝ) := by
          rw [div_le_iff₀ hMpos]; nlinarith
        linarith
    refine lt_of_le_of_lt (measure_mono hsub) ?_
    rw [volume_box3_Ioo (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_lt_top
  have hAeqB : volume (approxA M η) = volume (approxB M η) := by
    unfold approxB
    have himg : flipIso M '' approxA M η = flipIso M ⁻¹' approxA M η :=
      congr_fun (Set.image_eq_preimage_of_inverse (flipIso_invol M) (flipIso_invol M)) _
    rw [himg, (flipIso_measurePreserving M).measure_preimage_emb (flipHomeo M).measurableEmbedding]
  have hsep : ∀ x ∈ approxA M η, ∀ y ∈ approxB M η, η ≤ dist x y := by
    intro x hx y hy
    rcases hy with ⟨u, hu, rfl⟩
    have hf := flipIso_apply M u
    have hcoord0 : |x 0 - (flipIso M u) 0| ≤ dist x (flipIso M u) := by
      rw [dist_eq_norm]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - flipIso M u) (0 : Fin 3)
    have hcoord2 : |x 2 - (flipIso M u) 2| ≤ dist x (flipIso M u) := by
      rw [dist_eq_norm]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - flipIso M u) (2 : Fin 3)
    rcases hx with hxt | hxs
    · rcases hu with hut | hus
      · have : η ≤ x 0 - (flipIso M u) 0 := by linarith [hxt.1.1, hut.1.1, hf.1]
        exact this.trans ((le_abs_self _).trans hcoord0)
      · simp only [Set.mem_iUnion] at hus
        rcases hus with ⟨j, ⟨hu0a, _⟩, _, _⟩
        have : η ≤ x 0 - (flipIso M u) 0 := by linarith [hxt.1.1, hu0a, hf.1]
        exact this.trans ((le_abs_self _).trans hcoord0)
    · simp only [Set.mem_iUnion] at hxs
      rcases hxs with ⟨k, ⟨hx0a, _⟩, _, ⟨hx2a, hx2b⟩⟩
      rcases hu with hut | hus
      · have : η ≤ x 0 - (flipIso M u) 0 := by linarith [hx0a, hut.1.1, hf.1]
        exact this.trans ((le_abs_self _).trans hcoord0)
      · simp only [Set.mem_iUnion] at hus
        rcases hus with ⟨j, _, _, ⟨hu2a, hu2b⟩⟩
        let j' : ℕ := M ^ 2 - 1 - j.val
        have hj1 : (2 * j' + 1 : ℝ) / (M : ℝ) + η < (flipIso M u) 2 := by
          rw [hf.2.2]
          have hN : 2 * j' + 1 + (2 * j.val + 1) = 2 * M ^ 2 := by omega
          have hR : ((2 * j' + 1 + (2 * j.val + 1) : ℕ) : ℝ) = ((2 * M ^ 2 : ℕ) : ℝ) := by
            exact_mod_cast hN
          have heq : (2 * j' + 1 : ℝ) / (M : ℝ) = 2 * (M : ℝ) - (2 * (j : ℕ) + 1 : ℝ) / (M : ℝ) := by
            push_cast at hR ⊢; field_simp [hMpos.ne']; linarith
          linarith
        have hj2 : (flipIso M u) 2 < (2 * j' + 2 : ℝ) / (M : ℝ) - η := by
          rw [hf.2.2]
          have hN : 2 * j' + 2 + 2 * j.val = 2 * M ^ 2 := by omega
          have hR : ((2 * j' + 2 + 2 * j.val : ℕ) : ℝ) = ((2 * M ^ 2 : ℕ) : ℝ) := by
            exact_mod_cast hN
          have heq : (2 * j' + 2 : ℝ) / (M : ℝ) = 2 * (M : ℝ) - (2 * (j : ℕ) : ℝ) / (M : ℝ) := by
            push_cast at hR ⊢; field_simp [hMpos.ne']; linarith
          linarith
        rcases le_or_gt (k : ℕ) j' with hkj | hjk
        · have hle : (2 * (k : ℕ) + 1 : ℝ) / (M : ℝ) ≤ (2 * j' + 1 : ℝ) / (M : ℝ) := by gcongr
          have : η ≤ (flipIso M u) 2 - x 2 := by linarith
          calc
            η ≤ (flipIso M u) 2 - x 2 := this
            _ ≤ |x 2 - (flipIso M u) 2| := by rw [abs_sub_comm]; exact le_abs_self _
            _ ≤ dist x (flipIso M u) := hcoord2
        · have hle : (2 * j' + 2 : ℝ) / (M : ℝ) ≤ (2 * (k : ℕ) : ℝ) / (M : ℝ) := by
            have hN : 2 * j' + 2 ≤ 2 * (k : ℕ) := by omega
            have hR : (2 * j' + 2 : ℝ) ≤ 2 * (k : ℕ) := by exact_mod_cast hN
            exact div_le_div_of_nonneg_right hR hMpos.le
          have : η ≤ x 2 - (flipIso M u) 2 := by linarith
          exact this.trans ((le_abs_self _).trans hcoord2)
  exact ⟨hAo, hBo, hAc, hBc, hApos, hAfin, hAeqB, η, hη0, hsep⟩

lemma volume_symmDiff_approxA_le {M : ℕ} (hM : 1 ≤ M) {η : ℝ}
    (hη0 : 0 < η) :
    (volume (symmDiff (approxA M η) (idealA M))).toReal ≤ (8 * (M : ℝ) + 2 * (M : ℝ) ^ 2) * η := by
  have hMpos : (0 : ℝ) < M := by positivity
  have hsub1 : approxA M η \ idealA M ⊆ tube M η := by
    intro x ⟨hxA, hxNot⟩
    rcases hxA with ht | hs
    · exact ht
    · exfalso; apply hxNot
      simp only [Set.mem_iUnion] at hs
      rcases hs with ⟨k, ⟨hx0a, hx0b⟩, hx1, ⟨hx2a, hx2b⟩⟩
      refine ⟨⟨by linarith, hx0b⟩, hx1, ?_⟩
      simp only [evenZ, Set.mem_iUnion, Set.mem_Ioo]
      exact ⟨k, by linarith, by linarith⟩
  let strip0 : Set Space := box3 (Set.Ioc 0 (2 * η)) (Set.Ioo 0 1) (Set.Ioo 0 (2 * (M : ℝ)))
  let bSl : Fin (M ^ 2) → Set Space := fun k ↦
    box3 (Set.Ioo 0 1) (Set.Ioo 0 1)
      (Set.Ioc ((2 * (k : ℕ) : ℝ) / (M : ℝ)) ((2 * (k : ℕ) : ℝ) / (M : ℝ) + η))
  let tSl : Fin (M ^ 2) → Set Space := fun k ↦
    box3 (Set.Ioo 0 1) (Set.Ioo 0 1)
      (Set.Ico ((2 * (k : ℕ) + 1 : ℝ) / (M : ℝ) - η) ((2 * (k : ℕ) + 1 : ℝ) / (M : ℝ)))
  have hsub2 : idealA M \ approxA M η ⊆ strip0 ∪ (⋃ k, bSl k) ∪ (⋃ k, tSl k) := by
    intro x ⟨hxI, hxNot⟩
    rcases hxI with ⟨⟨hx0a, hx0b⟩, hx1, hx2⟩
    simp only [evenZ, Set.mem_iUnion, Set.mem_Ioo] at hx2
    rcases hx2 with ⟨k, hk1, hk2⟩
    by_cases h0 : x 0 ≤ 2 * η
    · left; left
      refine ⟨⟨hx0a, h0⟩, hx1, ⟨lt_of_le_of_lt (by positivity) hk1, ?_⟩⟩
      have hk_le : (2 * (k : ℕ) + 1 : ℝ) ≤ 2 * (M : ℝ) ^ 2 := by
        exact_mod_cast (show 2 * (k : ℕ) + 1 ≤ 2 * M ^ 2 by omega)
      have : (2 * (k : ℕ) + 1 : ℝ) / (M : ℝ) ≤ 2 * (M : ℝ) := by
        rw [div_le_iff₀ hMpos]; nlinarith
      linarith
    · push Not at h0
      by_cases hb : x 2 ≤ (2 * (k : ℕ) : ℝ) / (M : ℝ) + η
      · left; right
        exact Set.mem_iUnion.mpr ⟨k, ⟨⟨hx0a, hx0b⟩, hx1, ⟨hk1, hb⟩⟩⟩
      · push Not at hb
        by_cases ht : (2 * (k : ℕ) + 1 : ℝ) / (M : ℝ) - η ≤ x 2
        · right
          exact Set.mem_iUnion.mpr ⟨k, ⟨⟨hx0a, hx0b⟩, hx1, ⟨ht, hk2⟩⟩⟩
        · push Not at ht
          exfalso; apply hxNot
          exact Or.inr (Set.mem_iUnion.mpr ⟨k, ⟨⟨h0, hx0b⟩, hx1, ⟨hb, ht⟩⟩⟩)
  have hvol_tube : volume (tube M η) ≤ ENNReal.ofReal (4 * (M : ℝ) * η) := by
    unfold tube
    rw [volume_box3, Real.volume_Ioo, Real.volume_Ioo, Real.volume_Ioo]
    simp only [sub_zero, ENNReal.ofReal_one, mul_one]
    have h1 : (1 + η) - (1 - η) = 2 * η := by ring
    rw [h1, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have : (0 : ℝ) < 1 / (M : ℝ) := by positivity
    nlinarith
  have hvol_strip : volume strip0 ≤ ENNReal.ofReal (4 * (M : ℝ) * η) := by
    simp only [strip0]
    rw [volume_box3, Real.volume_Ioc, Real.volume_Ioo, Real.volume_Ioo]
    simp only [sub_zero, ENNReal.ofReal_one, mul_one]
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    linarith
  have hvol_b : volume (⋃ k, bSl k) ≤ ENNReal.ofReal ((M : ℝ) ^ 2 * η) := by
    calc
      volume (⋃ k, bSl k) ≤ ∑' k : Fin (M ^ 2), volume (bSl k) := measure_iUnion_le _
      _ = ∑ k : Fin (M ^ 2), ENNReal.ofReal η := by
        rw [tsum_fintype]
        congr 1; ext k
        simp only [bSl]
        rw [volume_box3, Real.volume_Ioo, Real.volume_Ioc]
        simp
      _ = ENNReal.ofReal ((M : ℝ) ^ 2 * η) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (M ^ 2 : ℕ))]
        push_cast; rfl
  have hvol_t : volume (⋃ k, tSl k) ≤ ENNReal.ofReal ((M : ℝ) ^ 2 * η) := by
    calc
      volume (⋃ k, tSl k) ≤ ∑' k : Fin (M ^ 2), volume (tSl k) := measure_iUnion_le _
      _ = ∑ k : Fin (M ^ 2), ENNReal.ofReal η := by
        rw [tsum_fintype]
        congr 1; ext k
        simp only [tSl]
        rw [volume_box3, Real.volume_Ioo, Real.volume_Ico]
        simp
      _ = ENNReal.ofReal ((M : ℝ) ^ 2 * η) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (M ^ 2 : ℕ))]
        push_cast; rfl
  have hvol_symm : volume (symmDiff (approxA M η) (idealA M)) ≤
      ENNReal.ofReal ((8 * (M : ℝ) + 2 * (M : ℝ) ^ 2) * η) := by
    rw [symmDiff_def]
    calc
      volume ((approxA M η \ idealA M) ∪ (idealA M \ approxA M η))
        ≤ volume (approxA M η \ idealA M) + volume (idealA M \ approxA M η) := measure_union_le _ _
      _ ≤ volume (tube M η) + volume (strip0 ∪ (⋃ k, bSl k) ∪ (⋃ k, tSl k)) :=
          add_le_add (measure_mono hsub1) (measure_mono hsub2)
      _ ≤ volume (tube M η) + (volume strip0 + volume (⋃ k, bSl k) + volume (⋃ k, tSl k)) := by
          gcongr
          calc
            volume (strip0 ∪ (⋃ k, bSl k) ∪ (⋃ k, tSl k))
              ≤ volume (strip0 ∪ (⋃ k, bSl k)) + volume (⋃ k, tSl k) := measure_union_le _ _
            _ ≤ volume strip0 + volume (⋃ k, bSl k) + volume (⋃ k, tSl k) := by
                gcongr; exact measure_union_le _ _
      _ ≤ ENNReal.ofReal (4 * (M : ℝ) * η) +
          (ENNReal.ofReal (4 * (M : ℝ) * η) + ENNReal.ofReal ((M : ℝ) ^ 2 * η) +
            ENNReal.ofReal ((M : ℝ) ^ 2 * η)) := by gcongr
      _ = ENNReal.ofReal ((8 * (M : ℝ) + 2 * (M : ℝ) ^ 2) * η) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_symm
  rwa [ENNReal.toReal_ofReal (by positivity)] at htoReal

lemma lower_bound : ∀ c ∈ upperBounds formFactors, 2 * Real.pi ≤ c := by
  intro c hc
  by_contra hlt
  push Not at hlt
  set τ : ℝ := 2 * Real.pi - c
  have hτ : 0 < τ := by linarith
  -- Step 1: Choose R ≥ 1 so 2π * (4/R + 3/R^2) < τ / 3
  obtain ⟨R, hR1, hRbound⟩ : ∃ R : ℝ, 1 ≤ R ∧ 2 * Real.pi * (4 / R + 3 / R ^ 2) < τ / 3 := by
    let R : ℝ := max 1 (42 * Real.pi / τ + 1)
    have hR1 : 1 ≤ R := le_max_left _ _
    have hR2 : 42 * Real.pi / τ < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hRpos : 0 < R := by linarith
    refine ⟨R, hR1, ?_⟩
    have h3 : 3 / R ^ 2 ≤ 3 / R := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hRpos) hRpos]; nlinarith
    have hsum : 4 / R + 3 / R ^ 2 ≤ 7 / R := by
      have : 4 / R + 3 / R = 7 / R := by ring
      linarith
    have h7 : 2 * Real.pi * (7 / R) < τ / 3 := by
      have hmul : 42 * Real.pi < R * τ := (div_lt_iff₀ hτ).mp hR2
      rw [show 2 * Real.pi * (7 / R) = (2 * Real.pi * 7) / R by ring, div_lt_iff₀ hRpos]
      linarith
    have : 2 * Real.pi * (4 / R + 3 / R ^ 2) ≤ 2 * Real.pi * (7 / R) := by gcongr
    linarith
  have hRpos : 0 < R := by linarith
  -- Step 2: Choose M ≥ 1 so 2π * (50 * R^6 / M) < τ / 3
  obtain ⟨M, hM1, hMbound⟩ : ∃ M : ℕ, 1 ≤ M ∧ 2 * Real.pi * (50 * R ^ 6 / (M : ℝ)) < τ / 3 := by
    let M : ℕ := max 1 (Nat.ceil (300 * Real.pi * R ^ 6 / τ) + 1)
    have hM1 : 1 ≤ M := le_max_left _ _
    have hM2 : 300 * Real.pi * R ^ 6 / τ < (M : ℝ) := by
      have hceil : 300 * Real.pi * R ^ 6 / τ ≤ (Nat.ceil (300 * Real.pi * R ^ 6 / τ) : ℝ) :=
        Nat.le_ceil _
      have hle : ((Nat.ceil (300 * Real.pi * R ^ 6 / τ) + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast le_max_right 1 _
      push_cast at hle
      linarith
    have hMpos : (0 : ℝ) < M := by positivity
    refine ⟨M, hM1, ?_⟩
    have h1 : 300 * Real.pi * R ^ 6 < (M : ℝ) * τ := (div_lt_iff₀ hτ).mp hM2
    have h2 : 2 * Real.pi * (50 * R ^ 6) < (τ / 3) * (M : ℝ) := by linarith
    calc
      2 * Real.pi * (50 * R ^ 6 / (M : ℝ))
        = (2 * Real.pi * (50 * R ^ 6)) / (M : ℝ) := by ring
      _ < τ / 3 := (div_lt_iff₀ hMpos).mpr h2
  have hMpos : (0 : ℝ) < M := by positivity
  -- So Q(idealA M, idealB M) > (2π - 2τ/3) * M
  have hQ_ideal : (2 * Real.pi - 2 * τ / 3) * (M : ℝ) <
      quadForm ((idealA M).indicator fun _ ↦ (1 : ℂ)) ((idealB M).indicator fun _ ↦ (1 : ℂ)) := by
    have h := quadForm_ideal_lower hM1 hR1
    have h1 : 2 * Real.pi * (M : ℝ) * (4 / R + 3 / R ^ 2 + 50 * R ^ 6 / (M : ℝ)) =
        (2 * Real.pi * (4 / R + 3 / R ^ 2) + 2 * Real.pi * (50 * R ^ 6 / (M : ℝ))) * (M : ℝ) := by
      ring
    rw [h1] at h
    have h2 : 2 * Real.pi * (4 / R + 3 / R ^ 2) + 2 * Real.pi * (50 * R ^ 6 / (M : ℝ)) <
        2 * τ / 3 := by linarith
    nlinarith
  -- Step 3: Pick small η > 0 so approxA M η, approxB M η give averagedHessian > c
  let K : ℝ := 8 * (M : ℝ) + 2 * (M : ℝ) ^ 2
  have hKpos : 0 < K := by positivity
  let δ1 : ℝ := (τ * (M : ℝ) / 12) / (4 * Real.pi * Real.sqrt (2 * (M : ℝ)) + 1)
  have hδ1_pos : 0 < δ1 := by positivity
  let η : ℝ := min (1 / (8 * (M : ℝ))) (min ((M : ℝ) / (2 * K))
    (min (δ1 ^ 2 / K) (τ * (M : ℝ) / (24 * Real.pi * K))))
  have hη0 : 0 < η := by
    simp only [η, lt_min_iff]
    refine ⟨by positivity, by positivity, by positivity, by positivity⟩
  have hη_lt : η < 1 / (4 * (M : ℝ)) := by
    have h1 : η ≤ 1 / (8 * (M : ℝ)) := min_le_left _ _
    have h2 : 1 / (8 * (M : ℝ)) < 1 / (4 * (M : ℝ)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  have hKη_le_half : K * η ≤ (M : ℝ) / 2 := by
    have h1 : η ≤ (M : ℝ) / (2 * K) := (min_le_right _ _).trans (min_le_left _ _)
    calc
      K * η ≤ K * ((M : ℝ) / (2 * K)) := by gcongr
      _ = (M : ℝ) / 2 := by field_simp [hKpos.ne']
  have hKη_le_sq : K * η ≤ δ1 ^ 2 := by
    have h1 : η ≤ δ1 ^ 2 / K := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    calc
      K * η ≤ K * (δ1 ^ 2 / K) := by gcongr
      _ = δ1 ^ 2 := by field_simp [hKpos.ne']
  have hKη_le_lin : 2 * Real.pi * (K * η) ≤ τ * (M : ℝ) / 12 := by
    have h1 : η ≤ τ * (M : ℝ) / (24 * Real.pi * K) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    calc
      2 * Real.pi * (K * η) ≤ 2 * Real.pi * (K * (τ * (M : ℝ) / (24 * Real.pi * K))) := by gcongr
      _ = τ * (M : ℝ) / 12 := by field_simp [Real.pi_ne_zero, hKpos.ne']; ring
  let A := approxA M η
  let B := approxB M η
  have hAdm : Admissible A B := admissible_approx hM1 hη0 hη_lt
  have hMemFF : |averagedHessian A B e2| ∈ formFactors :=
    ⟨A, B, hAdm, e2, norm_e2, rfl⟩
  have hle_c : |averagedHessian A B e2| ≤ c := hc hMemFF
  rcases hAdm with ⟨hAo, hBo, _, _, hApos, hAfin, hAeqB, ε, hε, hsep⟩
  have hBfin : volume B < ∞ := hAeqB ▸ hAfin
  let fA : Space → ℂ := A.indicator fun _ ↦ (1 : ℂ)
  let fB : Space → ℂ := B.indicator fun _ ↦ (1 : ℂ)
  let gA : Space → ℂ := (idealA M).indicator fun _ ↦ (1 : ℂ)
  let gB : Space → ℂ := (idealB M).indicator fun _ ↦ (1 : ℂ)
  have hAf_i : volume (idealA M) < ∞ := by rw [volume_idealA hM1]; exact ENNReal.ofReal_lt_top
  have hBf_i : volume (idealB M) < ∞ := by rw [volume_idealB hM1]; exact ENNReal.ofReal_lt_top
  have hfA1 : Integrable fA := (integrableOn_const hAfin.ne).integrable_indicator hAo.measurableSet
  have hfB1 : Integrable fB := (integrableOn_const hBfin.ne).integrable_indicator hBo.measurableSet
  have hgA1 : Integrable gA := (integrableOn_const hAf_i.ne).integrable_indicator (measurableSet_idealA M)
  have hgB1 : Integrable gB := (integrableOn_const hBf_i.ne).integrable_indicator (measurableSet_idealB M)
  have hfA2 : MemLp fA 2 := memLp_indicator_const 2 hAo.measurableSet 1 (Or.inr hAfin.ne)
  have hfB2 : MemLp fB 2 := memLp_indicator_const 2 hBo.measurableSet 1 (Or.inr hBfin.ne)
  have hgA2 : MemLp gA 2 := memLp_indicator_const 2 (measurableSet_idealA M) 1 (Or.inr hAf_i.ne)
  have hgB2 : MemLp gB 2 := memLp_indicator_const 2 (measurableSet_idealB M) 1 (Or.inr hBf_i.ne)
  have hsymmA : (volume (symmDiff A (idealA M))).toReal ≤ K * η :=
    volume_symmDiff_approxA_le hM1 hη0
  have hsymmB : (volume (symmDiff B (idealB M))).toReal = (volume (symmDiff A (idealA M))).toReal := by
    have heq_set : symmDiff B (idealB M) = flipIso M ⁻¹' symmDiff A (idealA M) := by
      have hBimg : B = flipIso M ⁻¹' A :=
        congr_fun (Set.image_eq_preimage_of_inverse (flipIso_invol M) (flipIso_invol M)) A
      have hIimg : idealB M = flipIso M ⁻¹' idealA M := by
        rw [← flipIso_idealA_eq_idealB hM1]
        exact congr_fun (Set.image_eq_preimage_of_inverse (flipIso_invol M) (flipIso_invol M)) (idealA M)
      rw [hBimg, hIimg]
      ext x; simp [symmDiff]
    rw [heq_set, (flipIso_measurePreserving M).measure_preimage_emb (flipHomeo M).measurableEmbedding]
  have hL2_ind : ∀ {S : Set Space}, MeasurableSet S →
      ∫ x : Space, ‖S.indicator (fun _ ↦ (1 : ℂ)) x‖ ^ 2 = (volume S).toReal := by
    intro S hS
    have : (fun x : Space ↦ ‖S.indicator (fun _ ↦ (1 : ℂ)) x‖ ^ 2) = S.indicator fun _ ↦ (1 : ℝ) := by
      ext x; by_cases hx : x ∈ S <;> simp [hx]
    rw [this, integral_indicator_const _ hS, smul_eq_mul, mul_one]; rfl
  have hL2_diff : ∀ {S T : Set Space}, MeasurableSet S → MeasurableSet T →
      ∫ x : Space, ‖S.indicator (fun _ ↦ (1 : ℂ)) x - T.indicator (fun _ ↦ (1 : ℂ)) x‖ ^ 2 =
        (volume (symmDiff S T)).toReal := by
    intro S T hS hT
    have : (fun x : Space ↦ ‖S.indicator (fun _ ↦ (1 : ℂ)) x - T.indicator (fun _ ↦ (1 : ℂ)) x‖ ^ 2) =
        (symmDiff S T).indicator fun _ ↦ (1 : ℝ) := by
      ext x
      by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T <;> simp [symmDiff, hxS, hxT]
    rw [this, integral_indicator_const _ (hS.symmDiff hT), smul_eq_mul, mul_one]; rfl
  have hvol_diff : |(volume A).toReal - (M : ℝ)| ≤ K * η := by
    have hvolI : (volume (idealA M)).toReal = (M : ℝ) := by
      rw [volume_idealA hM1, ENNReal.toReal_ofReal hMpos.le]
    have h1 : volume A ≤ volume (idealA M) + volume (symmDiff A (idealA M)) := by
      calc
        volume A ≤ volume (idealA M ∪ (A \ idealA M)) :=
          measure_mono fun x hx ↦ by by_cases h : x ∈ idealA M <;> [exact Or.inl h; exact Or.inr ⟨hx, h⟩]
        _ ≤ volume (idealA M) + volume (A \ idealA M) := measure_union_le _ _
        _ ≤ volume (idealA M) + volume (symmDiff A (idealA M)) := by
          gcongr; exact Set.subset_union_left
    have h2 : volume (idealA M) ≤ volume A + volume (symmDiff A (idealA M)) := by
      calc
        volume (idealA M) ≤ volume (A ∪ (idealA M \ A)) :=
          measure_mono fun x hx ↦ by by_cases h : x ∈ A <;> [exact Or.inl h; exact Or.inr ⟨hx, h⟩]
        _ ≤ volume A + volume (idealA M \ A) := measure_union_le _ _
        _ ≤ volume A + volume (symmDiff A (idealA M)) := by
          gcongr; exact Set.subset_union_right
    have hsymm_fin : volume (symmDiff A (idealA M)) ≠ ∞ := by
      refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hAfin.ne, hAf_i.ne⟩) ?_
      rw [symmDiff_def]
      exact (measure_union_le _ _).trans (add_le_add (measure_mono Set.sdiff_subset) (measure_mono Set.sdiff_subset))
    have h1R : (volume A).toReal ≤ (M : ℝ) + (volume (symmDiff A (idealA M))).toReal := by
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hAf_i.ne, hsymm_fin⟩) h1
      rw [ENNReal.toReal_add hAf_i.ne hsymm_fin, hvolI] at this; exact this
    have h2R : (M : ℝ) ≤ (volume A).toReal + (volume (symmDiff A (idealA M))).toReal := by
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hAfin.ne, hsymm_fin⟩) h2
      rw [ENNReal.toReal_add hAfin.ne hsymm_fin, hvolI] at this; exact this
    rw [abs_le]; constructor <;> linarith
  have hvolA_le : (volume A).toReal ≤ 2 * (M : ℝ) := by
    have := (abs_le.mp hvol_diff).2; linarith
  have hvolB_le : (volume B).toReal ≤ 2 * (M : ℝ) := by
    rw [← hAeqB]; exact hvolA_le
  have hQ_diff : |quadForm fA fB - quadForm gA gB| ≤
      4 * Real.pi * Real.sqrt (2 * (M : ℝ)) * Real.sqrt (K * η) := by
    have hsplit : quadForm fA fB - quadForm gA gB =
        quadForm (fA - gA) fB + quadForm gA (fB - gB) := by
      rw [quadForm_sub_left hfA1 hfA2 hgA1 hgA2 hfB1 hfB2,
        quadForm_sub_right hgA1 hgA2 hfB1 hfB2 hgB1 hgB2]
      ring
    rw [hsplit]
    have h1 : |quadForm (fA - gA) fB| ≤
        2 * Real.pi * Real.sqrt (K * η) * Real.sqrt (2 * (M : ℝ)) := by
      refine (quadForm_le (hfA1.sub hgA1) (hfA2.sub hgA2) hfB1 hfB2).trans ?_
      have hd : ∫ x : Space, ‖(fA - gA) x‖ ^ 2 = (volume (symmDiff A (idealA M))).toReal :=
        hL2_diff hAo.measurableSet (measurableSet_idealA M)
      have hb : ∫ x : Space, ‖fB x‖ ^ 2 = (volume B).toReal := hL2_ind hBo.measurableSet
      rw [hd, hb]
      gcongr
    have h2 : |quadForm gA (fB - gB)| ≤
        2 * Real.pi * Real.sqrt (2 * (M : ℝ)) * Real.sqrt (K * η) := by
      refine (quadForm_le hgA1 hgA2 (hfB1.sub hgB1) (hfB2.sub hgB2)).trans ?_
      have hd : ∫ x : Space, ‖(fB - gB) x‖ ^ 2 = (volume (symmDiff B (idealB M))).toReal :=
        hL2_diff hBo.measurableSet (measurableSet_idealB M)
      have ha : ∫ x : Space, ‖gA x‖ ^ 2 = (volume (idealA M)).toReal :=
        hL2_ind (measurableSet_idealA M)
      rw [hd, hsymmB, ha, volume_idealA hM1, ENNReal.toReal_ofReal hMpos.le]
      have hM2M : (M : ℝ) ≤ 2 * (M : ℝ) := by linarith
      gcongr
    have htri := abs_add_le (quadForm (fA - gA) fB) (quadForm gA (fB - gB))
    linarith
  have hQ_diff_small : |quadForm fA fB - quadForm gA gB| ≤ τ * (M : ℝ) / 12 := by
    have hsqrt : Real.sqrt (K * η) ≤ δ1 := by
      rw [← Real.sqrt_sq hδ1_pos.le]; exact Real.sqrt_le_sqrt hKη_le_sq
    calc
      |quadForm fA fB - quadForm gA gB|
        ≤ 4 * Real.pi * Real.sqrt (2 * (M : ℝ)) * Real.sqrt (K * η) := hQ_diff
      _ ≤ 4 * Real.pi * Real.sqrt (2 * (M : ℝ)) * δ1 := by gcongr
      _ ≤ (4 * Real.pi * Real.sqrt (2 * (M : ℝ)) + 1) * δ1 := by nlinarith [hδ1_pos]
      _ = τ * (M : ℝ) / 12 := by
        simp only [δ1]
        have hpos : 0 < 4 * Real.pi * Real.sqrt (2 * (M : ℝ)) + 1 := by positivity
        field_simp [hpos.ne']
  have hH_eq : averagedHessian A B e2 = quadForm fA fB / (volume A).toReal := by
    unfold averagedHessian
    rw [integral_directionalKernel_eq_quadForm hAo.measurableSet hBo.measurableSet hAfin hBfin hε hsep]
  have hvolA_pos : 0 < (volume A).toReal := ENNReal.toReal_pos hApos.ne' hAfin.ne
  have hH_gt : c < averagedHessian A B e2 := by
    rw [hH_eq, lt_div_iff₀ hvolA_pos]
    have h1 : quadForm gA gB - τ * (M : ℝ) / 12 ≤ quadForm fA fB := by
      have := (abs_le.mp hQ_diff_small).1; linarith
    have h2 : c * (volume A).toReal ≤ c * (M : ℝ) + 2 * Real.pi * (K * η) := by
      have hle_c_abs : |c| ≤ 2 * Real.pi := by
        have h0c : 0 ≤ c := (abs_nonneg _).trans hle_c
        rw [abs_of_nonneg h0c]; linarith
      have hmul : c * ((volume A).toReal - (M : ℝ)) ≤ 2 * Real.pi * (K * η) := by
        calc
          c * ((volume A).toReal - (M : ℝ))
            ≤ |c * ((volume A).toReal - (M : ℝ))| := le_abs_self _
          _ = |c| * |(volume A).toReal - (M : ℝ)| := abs_mul _ _
          _ ≤ 2 * Real.pi * (K * η) :=
              mul_le_mul hle_c_abs hvol_diff (abs_nonneg _) (by positivity)
      linarith
    have hcM : c * (M : ℝ) = 2 * Real.pi * (M : ℝ) - τ * (M : ℝ) := by
      simp only [τ]; ring
    have hQM : (2 * Real.pi - 2 * τ / 3) * (M : ℝ) =
        2 * Real.pi * (M : ℝ) - 2 * (τ * (M : ℝ)) / 3 := by ring
    have hQ_ideal' : 2 * Real.pi * (M : ℝ) - 2 * (τ * (M : ℝ)) / 3 < quadForm gA gB := by
      rwa [← hQM]
    have hτM_pos : 0 < τ * (M : ℝ) := mul_pos hτ hMpos
    linarith
  have : c < |averagedHessian A B e2| := lt_of_lt_of_le hH_gt (le_abs_self _)
  linarith

end LowerBound

theorem main : IsLUB formFactors (2 * Real.pi) :=
  ⟨upper_bound, lower_bound⟩

end Mo479316

theorem OMA.solution : type_of% @OMA.S_mo_479316.main :=
  Mo479316.main
