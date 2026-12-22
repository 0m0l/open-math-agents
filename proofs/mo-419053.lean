import OMAStatements.S_mo_419053

open OMA.S_mo_419053

namespace OMA.P_mo_419053

open MeasureTheory Set Filter Topology Real
open scoped FourierTransform ENNReal NNReal RealInnerProductSpace

lemma plancherel_L1_L2 {g : ℝ → ℂ} (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    ∫⁻ x : ℝ, ‖𝓕 g x‖ₑ ^ 2 = ∫⁻ u : ℝ, ‖g u‖ₑ ^ 2 := by
  let g₂ : Lp (α := ℝ) ℂ 2 := hg2.toLp g
  let G : Lp (α := ℝ) ℂ 2 := 𝓕 g₂
  have hG_ae : (G : ℝ → ℂ) =ᵐ[volume] 𝓕 g := by
    have hcont : Continuous (𝓕 g) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hg1
    have hloc : LocallyIntegrable (fun x : ℝ => G x - 𝓕 g x) volume :=
      ((Lp.memLp G).locallyIntegrable one_le_two).sub hcont.locallyIntegrable
    have hzero : (fun x : ℝ => G x - 𝓕 g x) =ᵐ[volume] 0 := by
      apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
      intro φ hφ_smooth hφ_cpt
      have hψ_cpt : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hφ_cpt.comp_left rfl
      have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ φ) := by fun_prop
      let ψ : SchwartzMap ℝ ℂ := hψ_cpt.toSchwartzMap hψ_smooth
      have hψ_int : Integrable (ψ : ℝ → ℂ) volume := ψ.integrable
      have h1 : Integrable (fun x : ℝ => (ψ x) * (G x)) volume := by
        exact (ψ.memLp 2 volume).integrable_mul (Lp.memLp G)
      have h2 : Integrable (fun x : ℝ => (ψ x) * (𝓕 g x)) volume := by
        have hbd : ∀ x : ℝ, ‖𝓕 g x‖ ≤ ∫ u : ℝ, ‖g u‖ := fun x =>
          VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume (innerₗ ℝ) g x
        refine (hψ_int.norm.mul_const (∫ u : ℝ, ‖g u‖)).mono' ?_ (Eventually.of_forall fun x => ?_)
        · exact (ψ.continuous.mul hcont).aestronglyMeasurable
        · rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hbd x) (norm_nonneg _)
      have hsub : (∫ x : ℝ, φ x • (G x - 𝓕 g x)) =
          (∫ x : ℝ, ψ x * G x) - (∫ x : ℝ, ψ x * 𝓕 g x) := by
        have heq : (fun x : ℝ => φ x • (G x - 𝓕 g x)) =
            fun x : ℝ => ψ x * G x - ψ x * 𝓕 g x := by
          ext x
          change (φ x : ℂ) * (G x - 𝓕 g x) = (φ x : ℂ) * G x - (φ x : ℂ) * 𝓕 g x
          ring
        rw [heq, integral_sub h1 h2]
      rw [hsub, sub_eq_zero]
      have hLHS : (∫ x : ℝ, ψ x * G x) = (G : TemperedDistribution ℝ ℂ) ψ := by
        rw [Lp.toTemperedDistribution_apply]
        rfl
      have hF : (G : TemperedDistribution ℝ ℂ) ψ = ∫ u : ℝ, (𝓕 ψ) u * g u := by
        rw [show (G : TemperedDistribution ℝ ℂ) = 𝓕 (g₂ : TemperedDistribution ℝ ℂ) from
          (Lp.fourier_toTemperedDistribution_eq g₂).symm]
        rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
        apply integral_congr_ae
        filter_upwards [hg2.coeFn_toLp] with u hu
        simp [g₂, hu, smul_eq_mul]
      have hflip : (∫ u : ℝ, (𝓕 ψ) u * g u) = ∫ x : ℝ, ψ x * 𝓕 g x := by
        have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
          (e := Real.fourierChar) (μ := volume) (ν := volume) (L := innerₗ ℝ)
          (f := (ψ : ℝ → ℂ)) (g := g)
          Real.continuous_fourierChar (innerSL ℝ).continuous₂ hψ_int hg1
        have hLflip : (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = innerₗ ℝ := by
          ext
          simp
        rw [hLflip] at h
        simp only [SchwartzMap.fourier_coe]
        simpa [smul_eq_mul, VectorFourier.fourierIntegral, Real.fourier_eq] using h
      rw [hLHS, hF, hflip]
    filter_upwards [hzero] with x hx
    exact sub_eq_zero.mp hx
  have hnorm : eLpNorm (G : ℝ → ℂ) 2 volume = eLpNorm g 2 volume := by
    have h1 : ‖G‖ = ‖g₂‖ := Lp.norm_fourier_eq g₂
    rw [Lp.norm_def, Lp.norm_def] at h1
    have h2 : eLpNorm (G : ℝ → ℂ) 2 volume = eLpNorm (g₂ : ℝ → ℂ) 2 volume := by
      exact ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top G) (Lp.eLpNorm_ne_top g₂) |>.mp h1
    rw [h2]
    exact eLpNorm_congr_ae hg2.coeFn_toLp
  have heq_eLp : eLpNorm (𝓕 g) 2 volume = eLpNorm g 2 volume := by
    rw [← eLpNorm_congr_ae hG_ae, hnorm]
  have hrpow : ∀ h : ℝ → ℂ, (eLpNorm h 2 volume) ^ (2 : ℝ) = ∫⁻ x : ℝ, ‖h x‖ₑ ^ 2 := by
    intro h
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one]
    congr 1
    ext x
    norm_cast
  rw [← hrpow (𝓕 g), ← hrpow g, heq_eLp]

noncomputable def arcExt (φ ψ : ℝ → ℝ) (S : Set ℝ) (f : ℝ → ℂ) (x₁ x₂ : ℝ) : ℂ :=
  ∫ θ in S, f θ * Complex.exp (-(2 * Real.pi * Complex.I * ((x₁ * φ θ + x₂ * ψ θ : ℝ) : ℂ)))

lemma continuous_arcExt {φ ψ : ℝ → ℝ} {S : Set ℝ} {f : ℝ → ℂ}
    (hφ : Continuous φ) (hψ : Continuous ψ) (hf : IntegrableOn f S) :
    Continuous (fun p : ℝ × ℝ => arcExt φ ψ S f p.1 p.2) := by
  refine continuous_of_dominated (bound := fun θ => ‖f θ‖) ?_ ?_ hf.norm ?_
  · intro p
    refine hf.aestronglyMeasurable.mul ?_
    have hc : Continuous (fun θ : ℝ =>
        Complex.exp (-(2 * Real.pi * Complex.I * ((p.1 * φ θ + p.2 * ψ θ : ℝ) : ℂ)))) := by
      fun_prop
    exact hc.aestronglyMeasurable
  · intro p
    filter_upwards with θ
    rw [norm_mul]
    have hexp : ‖Complex.exp (-(2 * Real.pi * Complex.I * ((p.1 * φ θ + p.2 * ψ θ : ℝ) : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : (-(2 * Real.pi * Complex.I * ((p.1 * φ θ + p.2 * ψ θ : ℝ) : ℂ))).re = 0 := by
        simp [Complex.mul_re, Complex.I_re, Complex.I_im]
      rw [hre, Real.exp_zero]
    rw [hexp, mul_one]
  · filter_upwards with θ
    have hc : Continuous (fun p : ℝ × ℝ =>
        f θ * Complex.exp (-(2 * Real.pi * Complex.I * ((p.1 * φ θ + p.2 * ψ θ : ℝ) : ℂ)))) := by
      fun_prop
    exact hc

lemma arcExt_l2_bound {φ φ' ψ inv : ℝ → ℝ} {S : Set ℝ} {f : ℝ → ℂ}
    (hS : MeasurableSet S)
    (hφ : Continuous φ) (hφ' : Measurable φ') (hψ : Continuous ψ) (hinv : Continuous inv)
    (hderiv : ∀ θ ∈ S, HasDerivWithinAt φ (φ' θ) S θ)
    (hinv_eq : ∀ θ ∈ S, inv (φ θ) = θ)
    (hc : ∀ θ ∈ S, (1 / 2 : ℝ) ≤ |φ' θ|)
    (hf_meas : Measurable f)
    (hf_int : IntegrableOn f S)
    (hf_l2 : ∫⁻ θ in S, ‖f θ‖ₑ ^ 2 < ⊤)
    (x₂ : ℝ) :
    ∫⁻ x₁ : ℝ, ‖arcExt φ ψ S f x₁ x₂‖ₑ ^ 2 ≤ 2 * ∫⁻ θ in S, ‖f θ‖ₑ ^ 2 := by
  have hInj : InjOn φ S := fun θ₁ h₁ θ₂ h₂ h => by
    rw [← hinv_eq θ₁ h₁, ← hinv_eq θ₂ h₂, h]
  have hImg_eq : φ '' S = (inv ⁻¹' S) ∩ {u : ℝ | φ (inv u) = u} := by
    ext u
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      exact ⟨by simpa [hinv_eq θ hθ] using hθ, by simp [hinv_eq θ hθ]⟩
    · rintro ⟨hu1, hu2⟩
      exact ⟨inv u, hu1, hu2⟩
  have hImg_meas : MeasurableSet (φ '' S) := by
    rw [hImg_eq]
    exact (hinv.measurable hS).inter (isClosed_eq (hφ.comp hinv) continuous_id).measurableSet
  let h : ℝ → ℂ := fun u =>
    (|φ' (inv u)|⁻¹ : ℝ) •
      (f (inv u) * Complex.exp (-(2 * Real.pi * Complex.I * ((x₂ * ψ (inv u) : ℝ) : ℂ))))
  let g : ℝ → ℂ := (φ '' S).indicator h
  have hg_meas : Measurable g := by
    refine Measurable.indicator ?_ hImg_meas
    have h1 : Measurable (fun u => |φ' (inv u)|⁻¹) :=
      ((hφ'.comp hinv.measurable).abs).inv
    have h2 : Measurable (fun u => f (inv u)) := hf_meas.comp hinv.measurable
    have h3 : Measurable (fun u =>
        Complex.exp (-(2 * Real.pi * Complex.I * ((x₂ * ψ (inv u) : ℝ) : ℂ)))) := by
      have hc3 : Continuous (fun u =>
          Complex.exp (-(2 * Real.pi * Complex.I * ((x₂ * ψ (inv u) : ℝ) : ℂ)))) := by
        fun_prop
      exact hc3.measurable
    exact h1.smul (h2.mul h3)
  have hexp_norm : ∀ r : ℝ, ‖Complex.exp (-(2 * Real.pi * Complex.I * (r : ℂ)))‖ = 1 := by
    intro r
    rw [Complex.norm_exp]
    have hre : (-(2 * Real.pi * Complex.I * (r : ℂ))).re = 0 := by
      simp [Complex.mul_re, Complex.I_re, Complex.I_im]
    rw [hre, Real.exp_zero]
  have hg_int : Integrable g volume := by
    rw [integrable_indicator_iff hImg_meas]
    rw [integrableOn_image_iff_integrableOn_abs_deriv_smul hS hderiv hInj]
    have hcongr : EqOn (fun θ => |φ' θ| • h (φ θ))
        (fun θ => f θ * Complex.exp (-(2 * Real.pi * Complex.I * ((x₂ * ψ θ : ℝ) : ℂ)))) S := by
      intro θ hθ
      have hpos : |φ' θ| ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (hc θ hθ))
      simp only [h, hinv_eq θ hθ, smul_smul, mul_inv_cancel₀ hpos, one_smul]
    rw [integrableOn_congr_fun hcongr hS]
    refine hf_int.norm.mono' ?_ (Eventually.of_forall fun θ => ?_)
    · refine hf_int.aestronglyMeasurable.mul ?_
      have hc4 : Continuous (fun θ =>
          Complex.exp (-(2 * Real.pi * Complex.I * ((x₂ * ψ θ : ℝ) : ℂ)))) := by
        fun_prop
      exact hc4.aestronglyMeasurable
    · rw [norm_mul, hexp_norm, mul_one]
  have hg_l2_bound : ∫⁻ u : ℝ, ‖g u‖ₑ ^ 2 ≤ 2 * ∫⁻ θ in S, ‖f θ‖ₑ ^ 2 := by
    have hstep1 : ∫⁻ u : ℝ, ‖g u‖ₑ ^ 2 = ∫⁻ u in φ '' S, ‖h u‖ₑ ^ 2 := by
      rw [← lintegral_indicator hImg_meas]
      congr 1
      ext u
      by_cases hu : u ∈ φ '' S <;> simp [g, hu]
    rw [hstep1, lintegral_image_eq_lintegral_abs_deriv_mul hS hderiv hInj]
    calc ∫⁻ θ in S, ENNReal.ofReal |φ' θ| * ‖h (φ θ)‖ₑ ^ 2
        = ∫⁻ θ in S, ENNReal.ofReal (|φ' θ|⁻¹) * ‖f θ‖ₑ ^ 2 := by
          refine setLIntegral_congr_fun hS (fun θ hθ => ?_)
          have hpos : 0 < |φ' θ| := lt_of_lt_of_le (by norm_num) (hc θ hθ)
          have hnorm_h : ‖h (φ θ)‖ₑ = ENNReal.ofReal (|φ' θ|⁻¹) * ‖f θ‖ₑ := by
            simp only [h, hinv_eq θ hθ]
            rw [← ofReal_norm_eq_enorm, norm_smul, Real.norm_of_nonneg (by positivity),
              norm_mul, hexp_norm, mul_one, ENNReal.ofReal_mul (by positivity),
              ofReal_norm_eq_enorm]
          rw [hnorm_h, mul_pow, ← mul_assoc, sq, ← mul_assoc]
          rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_inv_cancel₀ (ne_of_gt hpos),
            ENNReal.ofReal_one, one_mul]
      _ ≤ ∫⁻ θ in S, 2 * ‖f θ‖ₑ ^ 2 := by
          refine setLIntegral_mono_ae ?_ (Eventually.of_forall fun θ hθ => ?_)
          · exact ((hf_meas.enorm.pow_const 2).const_mul 2).aemeasurable
          · gcongr
            have hle : |φ' θ|⁻¹ ≤ 2 := by
              have h1 := hc θ hθ
              rw [inv_le_comm₀ (lt_of_lt_of_le (by norm_num) h1) (by norm_num)]
              linarith
            simpa using ENNReal.ofReal_le_ofReal hle
      _ = 2 * ∫⁻ θ in S, ‖f θ‖ₑ ^ 2 := lintegral_const_mul _ (hf_meas.enorm.pow_const 2)
  have hg_memLp : MemLp g 2 volume := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, one_div]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have hlt : ∫⁻ u : ℝ, ‖g u‖ₑ ^ 2 < ⊤ :=
      lt_of_le_of_lt hg_l2_bound (ENNReal.mul_lt_top (by norm_num) hf_l2)
    exact ne_of_lt (by simpa [ENNReal.rpow_two] using hlt)
  have hF_eq : ∀ x₁ : ℝ, 𝓕 g x₁ = arcExt φ ψ S f x₁ x₂ := by
    intro x₁
    rw [Real.fourier_real_eq_integral_exp_smul]
    have h1 : (∫ u : ℝ, Complex.exp (↑(-2 * Real.pi * u * x₁) * Complex.I) • g u) =
        ∫ u in φ '' S, Complex.exp (↑(-2 * Real.pi * u * x₁) * Complex.I) • h u := by
      rw [← integral_indicator hImg_meas]
      congr 1
      ext u
      by_cases hu : u ∈ φ '' S <;> simp [g, hu]
    rw [h1, integral_image_eq_integral_abs_deriv_smul hS hderiv hInj]
    refine setIntegral_congr_fun hS (fun θ hθ => ?_)
    have hpos : |φ' θ| ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (hc θ hθ))
    simp only [h, hinv_eq θ hθ, smul_eq_mul]
    have hcancel : ((|φ' θ| : ℝ) : ℂ) * ((|φ' θ|⁻¹ : ℝ) : ℂ) = 1 := by
      exact_mod_cast mul_inv_cancel₀ hpos
    calc |φ' θ| • (Complex.exp (↑(-2 * Real.pi * φ θ * x₁) * Complex.I) *
          (|φ' θ|⁻¹ • (f θ * Complex.exp (-(2 * Real.pi * Complex.I * ((x₂ * ψ θ : ℝ) : ℂ))))))
        = (((|φ' θ| : ℝ) : ℂ) * ((|φ' θ|⁻¹ : ℝ) : ℂ)) * f θ *
          (Complex.exp (↑(-2 * Real.pi * φ θ * x₁) * Complex.I) *
            Complex.exp (-(2 * Real.pi * Complex.I * ((x₂ * ψ θ : ℝ) : ℂ)))) := by
          simp only [Complex.real_smul]
          ring
      _ = f θ * Complex.exp (-(2 * Real.pi * Complex.I * ((x₁ * φ θ + x₂ * ψ θ : ℝ) : ℂ))) := by
          rw [hcancel, one_mul, ← Complex.exp_add]
          congr 2
          push_cast
          ring
  simp_rw [← hF_eq]
  rw [plancherel_L1_L2 hg_int hg_memLp]
  exact hg_l2_bound

lemma arcExt_weighted_bound {φ φ' ψ inv : ℝ → ℝ} {S : Set ℝ} {f : ℝ → ℂ} {s : ℝ}
    (hs : 1 / 2 < s)
    (hS : MeasurableSet S)
    (hφ : Continuous φ) (hφ' : Measurable φ') (hψ : Continuous ψ) (hinv : Continuous inv)
    (hderiv : ∀ θ ∈ S, HasDerivWithinAt φ (φ' θ) S θ)
    (hinv_eq : ∀ θ ∈ S, inv (φ θ) = θ)
    (hc : ∀ θ ∈ S, (1 / 2 : ℝ) ≤ |φ' θ|)
    (hf_meas : Measurable f)
    (hf_int : IntegrableOn f S)
    (hf_l2 : ∫⁻ θ in S, ‖f θ‖ₑ ^ 2 < ⊤) :
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (‖arcExt φ ψ S f p.1 p.2‖ ^ 2 * (1 + p.1 ^ 2 + p.2 ^ 2) ^ (-s))
      ≤ (∫⁻ y : ℝ, ENNReal.ofReal ((1 + y ^ 2) ^ (-s))) * (2 * ∫⁻ θ in S, ‖f θ‖ₑ ^ 2) := by
  have hs0 : 0 < s := by linarith
  have hcont : Continuous (fun p : ℝ × ℝ =>
      ENNReal.ofReal (‖arcExt φ ψ S f p.1 p.2‖ ^ 2 * (1 + p.1 ^ 2 + p.2 ^ 2) ^ (-s))) := by
    have h1 := continuous_arcExt hφ hψ hf_int
    have h2 : Continuous (fun p : ℝ × ℝ => (1 + p.1 ^ 2 + p.2 ^ 2) ^ (-s)) := by
      refine Continuous.rpow_const (by fun_prop) (fun p => Or.inl ?_)
      positivity
    exact ENNReal.continuous_ofReal.comp ((h1.norm.pow 2).mul h2)
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ hcont.measurable.aemeasurable]
  calc ∫⁻ y : ℝ, ∫⁻ x : ℝ,
        ENNReal.ofReal (‖arcExt φ ψ S f x y‖ ^ 2 * (1 + x ^ 2 + y ^ 2) ^ (-s))
      ≤ ∫⁻ y : ℝ, ∫⁻ x : ℝ,
          ENNReal.ofReal ((1 + y ^ 2) ^ (-s)) * ‖arcExt φ ψ S f x y‖ₑ ^ 2 := by
        refine lintegral_mono fun y => lintegral_mono fun x => ?_
        rw [ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
        have hnorm : ENNReal.ofReal (‖arcExt φ ψ S f x y‖ ^ 2) = ‖arcExt φ ψ S f x y‖ₑ ^ 2 := by
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
        rw [hnorm]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by linarith)
    _ = ∫⁻ y : ℝ, ENNReal.ofReal ((1 + y ^ 2) ^ (-s)) *
          ∫⁻ x : ℝ, ‖arcExt φ ψ S f x y‖ₑ ^ 2 := by
        refine lintegral_congr fun y => ?_
        have hmx : Measurable (fun x : ℝ => ‖arcExt φ ψ S f x y‖ₑ ^ 2) := by
          have hc1 : Continuous (fun x : ℝ => arcExt φ ψ S f x y) :=
            (continuous_arcExt hφ hψ hf_int).comp (continuous_id.prodMk continuous_const)
          exact hc1.measurable.enorm.pow_const 2
        exact lintegral_const_mul _ hmx
    _ ≤ ∫⁻ y : ℝ, ENNReal.ofReal ((1 + y ^ 2) ^ (-s)) * (2 * ∫⁻ θ in S, ‖f θ‖ₑ ^ 2) := by
        refine lintegral_mono fun y => ?_
        gcongr
        exact arcExt_l2_bound hS hφ hφ' hψ hinv hderiv hinv_eq hc hf_meas hf_int hf_l2 y
    _ = (∫⁻ y : ℝ, ENNReal.ofReal ((1 + y ^ 2) ^ (-s))) * (2 * ∫⁻ θ in S, ‖f θ‖ₑ ^ 2) := by
        have hm : Measurable (fun y : ℝ => ENNReal.ofReal ((1 + y ^ 2) ^ (-s))) := by
          have hc2 : Continuous (fun y : ℝ => (1 + y ^ 2) ^ (-s)) :=
            Continuous.rpow_const (by fun_prop) (fun y => Or.inl (by positivity))
          exact (ENNReal.continuous_ofReal.comp hc2).measurable
        exact lintegral_mul_const _ hm

lemma arcExt_weighted_bound_swap {φ φ' ψ inv : ℝ → ℝ} {S : Set ℝ} {f : ℝ → ℂ} {s : ℝ}
    (hs : 1 / 2 < s)
    (hS : MeasurableSet S)
    (hφ : Continuous φ) (hφ' : Measurable φ') (hψ : Continuous ψ) (hinv : Continuous inv)
    (hderiv : ∀ θ ∈ S, HasDerivWithinAt φ (φ' θ) S θ)
    (hinv_eq : ∀ θ ∈ S, inv (φ θ) = θ)
    (hc : ∀ θ ∈ S, (1 / 2 : ℝ) ≤ |φ' θ|)
    (hf_meas : Measurable f)
    (hf_int : IntegrableOn f S)
    (hf_l2 : ∫⁻ θ in S, ‖f θ‖ₑ ^ 2 < ⊤) :
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (‖arcExt ψ φ S f p.1 p.2‖ ^ 2 * (1 + p.1 ^ 2 + p.2 ^ 2) ^ (-s))
      ≤ (∫⁻ y : ℝ, ENNReal.ofReal ((1 + y ^ 2) ^ (-s))) * (2 * ∫⁻ θ in S, ‖f θ‖ₑ ^ 2) := by
  have hswap : ∀ x₁ x₂ : ℝ, arcExt ψ φ S f x₁ x₂ = arcExt φ ψ S f x₂ x₁ := by
    intro x₁ x₂
    simp only [arcExt]
    congr 1
    ext θ
    rw [show x₁ * ψ θ + x₂ * φ θ = x₂ * φ θ + x₁ * ψ θ by ring]
  have hmp : MeasurePreserving Prod.swap (volume : Measure (ℝ × ℝ)) volume :=
    Measure.measurePreserving_swap
  have heq : ∫⁻ p : ℝ × ℝ,
        ENNReal.ofReal (‖arcExt ψ φ S f p.1 p.2‖ ^ 2 * (1 + p.1 ^ 2 + p.2 ^ 2) ^ (-s)) =
      ∫⁻ p : ℝ × ℝ,
        ENNReal.ofReal (‖arcExt φ ψ S f p.1 p.2‖ ^ 2 * (1 + p.1 ^ 2 + p.2 ^ 2) ^ (-s)) := by
    rw [← hmp.lintegral_comp_emb MeasurableEquiv.prodComm.measurableEmbedding]
    refine lintegral_congr fun p => ?_
    simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap, hswap]
    rw [show 1 + p.2 ^ 2 + p.1 ^ 2 = 1 + p.1 ^ 2 + p.2 ^ 2 by ring]
  rw [heq]
  exact arcExt_weighted_bound hs hS hφ hφ' hψ hinv hderiv hinv_eq hc hf_meas hf_int hf_l2

lemma weight_lintegral_lt_top {s : ℝ} (hs : 1 / 2 < s) :
    ∫⁻ y : ℝ, ENNReal.ofReal ((1 + y ^ 2) ^ (-s)) < ⊤ := by
  have hint : Integrable (fun y : ℝ => ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(2 * s) / 2)) volume := by
    apply integrable_rpow_neg_one_add_norm_sq
    simp only [Module.finrank_self, Nat.cast_one]
    linarith
  have hcongr : (fun y : ℝ => ENNReal.ofReal ((1 + y ^ 2) ^ (-s))) =
      fun y : ℝ => ‖((1 : ℝ) + ‖y‖ ^ 2) ^ (-(2 * s) / 2)‖ₑ := by
    ext y
    have hnonneg : 0 ≤ (1 + y ^ 2) ^ (-s) := by positivity
    rw [← ofReal_norm_eq_enorm, Real.norm_of_nonneg (by positivity)]
    congr 1
    rw [Real.norm_eq_abs, sq_abs]
    congr 1
    ring
  rw [hcongr]
  exact hint.2

lemma half_le_sqrt_two_div_two : (1 / 2 : ℝ) ≤ Real.sqrt 2 / 2 := by
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  linarith

lemma sum_five_sq_le (a₁ a₂ a₃ a₄ a₅ : ℂ) :
    ‖a₁ + a₂ + a₃ + a₄ + a₅‖ ^ 2 ≤ 5 * (‖a₁‖ ^ 2 + ‖a₂‖ ^ 2 + ‖a₃‖ ^ 2 + ‖a₄‖ ^ 2 + ‖a₅‖ ^ 2) := by
  have htri : ‖a₁ + a₂ + a₃ + a₄ + a₅‖ ≤ ‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖ + ‖a₅‖ := by
    calc ‖a₁ + a₂ + a₃ + a₄ + a₅‖
        ≤ ‖a₁ + a₂ + a₃ + a₄‖ + ‖a₅‖ := norm_add_le _ _
      _ ≤ ‖a₁ + a₂ + a₃‖ + ‖a₄‖ + ‖a₅‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖a₁ + a₂‖ + ‖a₃‖ + ‖a₄‖ + ‖a₅‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖ + ‖a₅‖ := by gcongr; exact norm_add_le _ _
  have hsq : ‖a₁ + a₂ + a₃ + a₄ + a₅‖ ^ 2 ≤ (‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖ + ‖a₅‖) ^ 2 := by
    exact pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖a₁‖ - ‖a₂‖), sq_nonneg (‖a₁‖ - ‖a₃‖), sq_nonneg (‖a₁‖ - ‖a₄‖),
    sq_nonneg (‖a₁‖ - ‖a₅‖), sq_nonneg (‖a₂‖ - ‖a₃‖), sq_nonneg (‖a₂‖ - ‖a₄‖),
    sq_nonneg (‖a₂‖ - ‖a₅‖), sq_nonneg (‖a₃‖ - ‖a₄‖), sq_nonneg (‖a₃‖ - ‖a₅‖),
    sq_nonneg (‖a₄‖ - ‖a₅‖)]

end OMA.P_mo_419053

open OMA.P_mo_419053 MeasureTheory Set Real
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_419053.main := by
  intro s hs
  let W : ℝ≥0∞ := ∫⁻ y : ℝ, ENNReal.ofReal ((1 + y ^ 2) ^ (-s))
  have hW_lt : W < ⊤ := weight_lintegral_lt_top hs
  let C : ℝ := 10 * W.toReal + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun f hf_meas => ?_⟩
  by_cases htop : ∫⁻ θ in Ioc 0 (2 * Real.pi), ‖f θ‖ₑ ^ 2 = ⊤
  · rw [htop, ENNReal.mul_top (by positivity)]
    exact le_top
  have hf_l2 : ∫⁻ θ in Ioc 0 (2 * Real.pi), ‖f θ‖ₑ ^ 2 < ⊤ := lt_top_iff_ne_top.mpr htop
  have hf_memLp2 : MemLp f 2 (volume.restrict (Ioc 0 (2 * Real.pi))) := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, one_div]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    simpa [ENNReal.rpow_two] using htop
  haveI : IsFiniteMeasure (volume.restrict (Ioc 0 (2 * Real.pi))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hf_int : IntegrableOn f (Ioc 0 (2 * Real.pi)) := by
    rw [IntegrableOn, ← memLp_one_iff_integrable]
    exact hf_memLp2.mono_exponent (by norm_num)
  let S₁ : Set ℝ := Ioc 0 (Real.pi / 4)
  let S₂ : Set ℝ := Ioc (Real.pi / 4) (3 * Real.pi / 4)
  let S₃ : Set ℝ := Ioc (3 * Real.pi / 4) (5 * Real.pi / 4)
  let S₄ : Set ℝ := Ioc (5 * Real.pi / 4) (7 * Real.pi / 4)
  let S₅ : Set ℝ := Ioc (7 * Real.pi / 4) (2 * Real.pi)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hU12 : S₁ ∪ S₂ = Ioc 0 (3 * Real.pi / 4) :=
    Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)
  have hU123 : (S₁ ∪ S₂) ∪ S₃ = Ioc 0 (5 * Real.pi / 4) := by
    rw [hU12]; exact Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)
  have hU1234 : ((S₁ ∪ S₂) ∪ S₃) ∪ S₄ = Ioc 0 (7 * Real.pi / 4) := by
    rw [hU123]; exact Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)
  have hU : (((S₁ ∪ S₂) ∪ S₃) ∪ S₄) ∪ S₅ = Ioc 0 (2 * Real.pi) := by
    rw [hU1234]; exact Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)
  have hD12 : Disjoint S₁ S₂ := Ioc_disjoint_Ioc_of_le (le_refl _)
  have hD123 : Disjoint (S₁ ∪ S₂) S₃ := by rw [hU12]; exact Ioc_disjoint_Ioc_of_le (le_refl _)
  have hD1234 : Disjoint ((S₁ ∪ S₂) ∪ S₃) S₄ := by rw [hU123]; exact Ioc_disjoint_Ioc_of_le (le_refl _)
  have hD12345 : Disjoint (((S₁ ∪ S₂) ∪ S₃) ∪ S₄) S₅ := by rw [hU1234]; exact Ioc_disjoint_Ioc_of_le (le_refl _)
  have hsub1 : S₁ ⊆ Ioc 0 (2 * Real.pi) := Ioc_subset_Ioc (le_refl _) (by linarith)
  have hsub2 : S₂ ⊆ Ioc 0 (2 * Real.pi) := Ioc_subset_Ioc (by linarith) (by linarith)
  have hsub3 : S₃ ⊆ Ioc 0 (2 * Real.pi) := Ioc_subset_Ioc (by linarith) (by linarith)
  have hsub4 : S₄ ⊆ Ioc 0 (2 * Real.pi) := Ioc_subset_Ioc (by linarith) (by linarith)
  have hsub5 : S₅ ⊆ Ioc 0 (2 * Real.pi) := Ioc_subset_Ioc (by linarith) (le_refl _)
  have hsplit : ∀ x₁ x₂ : ℝ, ext f !₂[x₁, x₂] =
      arcExt Real.cos Real.sin S₁ f x₁ x₂ +
      arcExt Real.cos Real.sin S₂ f x₁ x₂ +
      arcExt Real.cos Real.sin S₃ f x₁ x₂ +
      arcExt Real.cos Real.sin S₄ f x₁ x₂ +
      arcExt Real.cos Real.sin S₅ f x₁ x₂ := by
    intro x₁ x₂
    have heq_integrand : ∀ θ : ℝ,
        f θ * Complex.exp (-(2 * Real.pi * Complex.I * ((inner ℝ !₂[x₁, x₂] (omega θ) : ℝ) : ℂ))) =
        f θ * Complex.exp (-(2 * Real.pi * Complex.I * ((x₁ * Real.cos θ + x₂ * Real.sin θ : ℝ) : ℂ))) := by
      intro θ
      congr 4
      simp [omega, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    have hint_g : IntegrableOn (fun θ =>
        f θ * Complex.exp (-(2 * Real.pi * Complex.I * ((x₁ * Real.cos θ + x₂ * Real.sin θ : ℝ) : ℂ))))
        (Ioc 0 (2 * Real.pi)) := by
      refine hf_int.norm.mono' ?_ (Filter.Eventually.of_forall fun θ => ?_)
      · refine hf_int.aestronglyMeasurable.mul ?_
        have hc : Continuous (fun θ =>
            Complex.exp (-(2 * Real.pi * Complex.I * ((x₁ * Real.cos θ + x₂ * Real.sin θ : ℝ) : ℂ)))) := by
          fun_prop
        exact hc.aestronglyMeasurable
      · rw [norm_mul, Complex.norm_exp]
        have hre : (-(2 * Real.pi * Complex.I * ((x₁ * Real.cos θ + x₂ * Real.sin θ : ℝ) : ℂ))).re = 0 := by
          simp [Complex.mul_re, Complex.I_re, Complex.I_im]
        rw [hre, Real.exp_zero, mul_one]
    simp only [S_mo_419053.ext, heq_integrand, arcExt]
    rw [← hU]
    rw [setIntegral_union hD12345 measurableSet_Ioc
      (hint_g.mono_set (by rw [hU1234]; exact Ioc_subset_Ioc (le_refl _) (by linarith)))
      (hint_g.mono_set hsub5)]
    rw [setIntegral_union hD1234 measurableSet_Ioc
      (hint_g.mono_set (by rw [hU123]; exact Ioc_subset_Ioc (le_refl _) (by linarith)))
      (hint_g.mono_set hsub4)]
    rw [setIntegral_union hD123 measurableSet_Ioc
      (hint_g.mono_set (by rw [hU12]; exact Ioc_subset_Ioc (le_refl _) (by linarith)))
      (hint_g.mono_set hsub3)]
    rw [setIntegral_union hD12 measurableSet_Ioc
      (hint_g.mono_set hsub1) (hint_g.mono_set hsub2)]
  -- Measure-preserving equivalence EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ
  let e : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have he_mp : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  have he_apply : ∀ p : ℝ × ℝ, e p = !₂[p.1, p.2] := by
    intro p
    ext i
    fin_cases i <;> rfl
  have hnorm_sq : ∀ p : ℝ × ℝ, ‖!₂[p.1, p.2]‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
    intro p
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Fin.sum_univ_two]
  have hlhs : ∫⁻ x : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal (‖ext f x‖ ^ 2 * (1 + ‖x‖ ^ 2) ^ (-s)) =
      ∫⁻ p : ℝ × ℝ,
        ENNReal.ofReal (‖ext f !₂[p.1, p.2]‖ ^ 2 * (1 + p.1 ^ 2 + p.2 ^ 2) ^ (-s)) := by
    rw [← he_mp.lintegral_comp_emb e.measurableEmbedding]
    refine lintegral_congr fun p => ?_
    simp only [Function.comp_apply, he_apply, hnorm_sq, add_assoc]
  rw [hlhs]
  -- Bound each of the 5 arcs
  have hB1 : ∫⁻ p : ℝ × ℝ,
        ENNReal.ofReal (‖arcExt Real.cos Real.sin S₁ f p.1 p.2‖ ^ 2 * (1 + p.1 ^ 2 + p.2 ^ 2) ^ (-s)) ≤
      W * (2 * ∫⁻ θ in S₁, ‖f θ‖ₑ ^ 2) := by
    refine arcExt_weighted_bound_swap hs measurableSet_Ioc
      Real.continuous_sin Real.continuous_cos.measurable Real.continuous_cos Real.continuous_arcsin
      (fun θ _ => (Real.hasDerivAt_sin θ).hasDerivWithinAt)
      (fun θ hθ => Real.arcsin_sin (by linarith [hθ.1]) (by linarith [hθ.2]))
      (fun θ hθ => ?_) hf_meas (hf_int.mono_set hsub1)
      (lt_of_le_of_lt (lintegral_mono_set hsub1) hf_l2)
    have hcos : Real.sqrt 2 / 2 ≤ Real.cos θ := by
      rw [← Real.cos_pi_div_four]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (le_of_lt hθ.1) (by linarith [hθ.2]) hθ.2
    rw [abs_of_nonneg (by linarith [half_le_sqrt_two_div_two])]
    linarith [half_le_sqrt_two_div_two]
  have hB2 : ∫⁻ p : ℝ × ℝ,
        ENNReal.ofReal (‖arcExt Real.cos Real.sin S₂ f p.1 p.2‖ ^ 2 * (1 + p.1 ^ 2 + p.2 ^ 2) ^ (-s)) ≤
      W * (2 * ∫⁻ θ in S₂, ‖f θ‖ₑ ^ 2) := by
    refine arcExt_weighted_bound hs measurableSet_Ioc
      Real.continuous_cos Real.continuous_sin.neg.measurable Real.continuous_sin Real.continuous_arccos
      (fun θ _ => (Real.hasDerivAt_cos θ).hasDerivWithinAt)
      (fun θ hθ => Real.arccos_cos (by linarith [hθ.1]) (by linarith [hθ.2]))
      (fun θ hθ => ?_) hf_meas (hf_int.mono_set hsub2)
      (lt_of_le_of_lt (lintegral_mono_set hsub2) hf_l2)
    simp only [Pi.neg_apply, abs_neg]
    have hsin : Real.sqrt 2 / 2 ≤ Real.sin θ := by
      by_cases hle : θ ≤ Real.pi / 2
      · rw [← Real.sin_pi_div_four]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθ.1]) hle (le_of_lt hθ.1)
      · push_neg at hle
        rw [← Real.sin_pi_sub θ, ← Real.sin_pi_div_four]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθ.2]) (by linarith) (by linarith [hθ.2])
    rw [abs_of_nonneg (by linarith [half_le_sqrt_two_div_two])]
    linarith [half_le_sqrt_two_div_two]
  have hB3 : ∫⁻ p : ℝ × ℝ,
        ENNReal.ofReal (‖arcExt Real.cos Real.sin S₃ f p.1 p.2‖ ^ 2 * (1 + p.1 ^ 2 + p.2 ^ 2) ^ (-s)) ≤
      W * (2 * ∫⁻ θ in S₃, ‖f θ‖ₑ ^ 2) := by
    refine arcExt_weighted_bound_swap (inv := fun u => Real.pi - Real.arcsin u) hs measurableSet_Ioc
      Real.continuous_sin Real.continuous_cos.measurable Real.continuous_cos
      (continuous_const.sub Real.continuous_arcsin)
      (fun θ _ => (Real.hasDerivAt_sin θ).hasDerivWithinAt)
      (fun θ hθ => ?_) (fun θ hθ => ?_) hf_meas (hf_int.mono_set hsub3)
      (lt_of_le_of_lt (lintegral_mono_set hsub3) hf_l2)
    · rw [← Real.sin_pi_sub θ, Real.arcsin_sin (by linarith [hθ.2]) (by linarith [hθ.1])]
      ring
    · have hcos : Real.sqrt 2 / 2 ≤ -Real.cos θ := by
        rw [← Real.cos_pi_sub θ, ← Real.cos_pi_div_four]
        by_cases hle : θ ≤ Real.pi
        · exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [hθ.1]) (by linarith [hθ.1])
        · push_neg at hle
          rw [← Real.cos_neg (Real.pi - θ)]
          exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [hθ.2]) (by linarith [hθ.2])
      rw [abs_of_nonpos (by linarith [half_le_sqrt_two_div_two])]
      linarith [half_le_sqrt_two_div_two]
  have hB4 : ∫⁻ p : ℝ × ℝ,
        ENNReal.ofReal (‖arcExt Real.cos Real.sin S₄ f p.1 p.2‖ ^ 2 * (1 + p.1 ^ 2 + p.2 ^ 2) ^ (-s)) ≤
      W * (2 * ∫⁻ θ in S₄, ‖f θ‖ₑ ^ 2) := by
    refine arcExt_weighted_bound (inv := fun u => 2 * Real.pi - Real.arccos u) hs measurableSet_Ioc
      Real.continuous_cos Real.continuous_sin.neg.measurable Real.continuous_sin
      (continuous_const.sub Real.continuous_arccos)
      (fun θ _ => (Real.hasDerivAt_cos θ).hasDerivWithinAt)
      (fun θ hθ => ?_) (fun θ hθ => ?_) hf_meas (hf_int.mono_set hsub4)
      (lt_of_le_of_lt (lintegral_mono_set hsub4) hf_l2)
    · have hcos_eq : Real.cos (2 * Real.pi - θ) = Real.cos θ := by
        rw [Real.cos_two_pi_sub]
      rw [← hcos_eq, Real.arccos_cos (by linarith [hθ.2]) (by linarith [hθ.1])]
      ring
    · simp only [Pi.neg_apply, abs_neg]
      have hsin : Real.sqrt 2 / 2 ≤ -Real.sin θ := by
        have h1 : -Real.sin θ = Real.sin (θ - Real.pi) := by
          rw [Real.sin_sub_pi]
        rw [h1]
        by_cases hle : θ - Real.pi ≤ Real.pi / 2
        · rw [← Real.sin_pi_div_four]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθ.1]) hle (by linarith [hθ.1])
        · push_neg at hle
          rw [← Real.sin_pi_sub (θ - Real.pi), ← Real.sin_pi_div_four]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθ.2]) (by linarith) (by linarith [hθ.2])
      rw [abs_of_nonpos (by linarith [half_le_sqrt_two_div_two])]
      linarith [half_le_sqrt_two_div_two]
  have hB5 : ∫⁻ p : ℝ × ℝ,
        ENNReal.ofReal (‖arcExt Real.cos Real.sin S₅ f p.1 p.2‖ ^ 2 * (1 + p.1 ^ 2 + p.2 ^ 2) ^ (-s)) ≤
      W * (2 * ∫⁻ θ in S₅, ‖f θ‖ₑ ^ 2) := by
    refine arcExt_weighted_bound_swap (inv := fun u => 2 * Real.pi + Real.arcsin u) hs measurableSet_Ioc
      Real.continuous_sin Real.continuous_cos.measurable Real.continuous_cos
      (continuous_const.add Real.continuous_arcsin)
      (fun θ _ => (Real.hasDerivAt_sin θ).hasDerivWithinAt)
      (fun θ hθ => ?_) (fun θ hθ => ?_) hf_meas (hf_int.mono_set hsub5)
      (lt_of_le_of_lt (lintegral_mono_set hsub5) hf_l2)
    · have hsin_eq : Real.sin (θ - 2 * Real.pi) = Real.sin θ := by
        rw [Real.sin_sub_two_pi]
      rw [← hsin_eq, Real.arcsin_sin (by linarith [hθ.1]) (by linarith [hθ.2])]
      ring
    · have hcos : Real.sqrt 2 / 2 ≤ Real.cos θ := by
        rw [← Real.cos_two_pi_sub θ, ← Real.cos_pi_div_four]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hθ.2]) (by linarith [hθ.1]) (by linarith [hθ.1])
      rw [abs_of_nonneg (by linarith [half_le_sqrt_two_div_two])]
      linarith [half_le_sqrt_two_div_two]
  -- Combine the 5 bounds
  have hA_meas : ∀ S : Set ℝ, IntegrableOn f S →
      Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal (‖arcExt Real.cos Real.sin S f p.1 p.2‖ ^ 2 * (1 + p.1 ^ 2 + p.2 ^ 2) ^ (-s))) := by
    intro S hS_int
    have h1 := continuous_arcExt Real.continuous_cos Real.continuous_sin hS_int
    have h2 : Continuous (fun p : ℝ × ℝ => (1 + p.1 ^ 2 + p.2 ^ 2) ^ (-s)) :=
      Continuous.rpow_const (by fun_prop) (fun p => Or.inl (by positivity))
    exact (ENNReal.continuous_ofReal.comp ((h1.norm.pow 2).mul h2)).measurable
  let F : Set ℝ → ℝ × ℝ → ℝ≥0∞ := fun S p =>
    ENNReal.ofReal (‖arcExt Real.cos Real.sin S f p.1 p.2‖ ^ 2 * (1 + p.1 ^ 2 + p.2 ^ 2) ^ (-s))
  have hpointwise : ∀ p : ℝ × ℝ,
      ENNReal.ofReal (‖ext f !₂[p.1, p.2]‖ ^ 2 * (1 + p.1 ^ 2 + p.2 ^ 2) ^ (-s)) ≤
        5 * (F S₁ p + F S₂ p + F S₃ p + F S₄ p + F S₅ p) := by
    intro p
    rw [hsplit p.1 p.2]
    have hw_nonneg : 0 ≤ (1 + p.1 ^ 2 + p.2 ^ 2) ^ (-s) := by positivity
    have h5 := sum_five_sq_le
      (arcExt Real.cos Real.sin S₁ f p.1 p.2)
      (arcExt Real.cos Real.sin S₂ f p.1 p.2)
      (arcExt Real.cos Real.sin S₃ f p.1 p.2)
      (arcExt Real.cos Real.sin S₄ f p.1 p.2)
      (arcExt Real.cos Real.sin S₅ f p.1 p.2)
    have hmul : ‖arcExt Real.cos Real.sin S₁ f p.1 p.2 +
        arcExt Real.cos Real.sin S₂ f p.1 p.2 +
        arcExt Real.cos Real.sin S₃ f p.1 p.2 +
        arcExt Real.cos Real.sin S₄ f p.1 p.2 +
        arcExt Real.cos Real.sin S₅ f p.1 p.2‖ ^ 2 * (1 + p.1 ^ 2 + p.2 ^ 2) ^ (-s) ≤
      5 * (‖arcExt Real.cos Real.sin S₁ f p.1 p.2‖ ^ 2 * (1 + p.1 ^ 2 + p.2 ^ 2) ^ (-s) +
           ‖arcExt Real.cos Real.sin S₂ f p.1 p.2‖ ^ 2 * (1 + p.1 ^ 2 + p.2 ^ 2) ^ (-s) +
           ‖arcExt Real.cos Real.sin S₃ f p.1 p.2‖ ^ 2 * (1 + p.1 ^ 2 + p.2 ^ 2) ^ (-s) +
           ‖arcExt Real.cos Real.sin S₄ f p.1 p.2‖ ^ 2 * (1 + p.1 ^ 2 + p.2 ^ 2) ^ (-s) +
           ‖arcExt Real.cos Real.sin S₅ f p.1 p.2‖ ^ 2 * (1 + p.1 ^ 2 + p.2 ^ 2) ^ (-s)) := by
      have := mul_le_mul_of_nonneg_right h5 hw_nonneg
      linarith
    calc ENNReal.ofReal _
        ≤ ENNReal.ofReal (5 * (
            ‖arcExt Real.cos Real.sin S₁ f p.1 p.2‖ ^ 2 * (1 + p.1 ^ 2 + p.2 ^ 2) ^ (-s) +
            ‖arcExt Real.cos Real.sin S₂ f p.1 p.2‖ ^ 2 * (1 + p.1 ^ 2 + p.2 ^ 2) ^ (-s) +
            ‖arcExt Real.cos Real.sin S₃ f p.1 p.2‖ ^ 2 * (1 + p.1 ^ 2 + p.2 ^ 2) ^ (-s) +
            ‖arcExt Real.cos Real.sin S₄ f p.1 p.2‖ ^ 2 * (1 + p.1 ^ 2 + p.2 ^ 2) ^ (-s) +
            ‖arcExt Real.cos Real.sin S₅ f p.1 p.2‖ ^ 2 * (1 + p.1 ^ 2 + p.2 ^ 2) ^ (-s))) :=
          ENNReal.ofReal_le_ofReal hmul
      _ = 5 * (F S₁ p + F S₂ p + F S₃ p + F S₄ p + F S₅ p) := by
          rw [ENNReal.ofReal_mul (by norm_num)]
          simp only [F, ENNReal.ofReal_ofNat]
          congr 1
          repeat rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  have hsum_Ioc : (∫⁻ θ in S₁, ‖f θ‖ₑ ^ 2) + (∫⁻ θ in S₂, ‖f θ‖ₑ ^ 2) +
      (∫⁻ θ in S₃, ‖f θ‖ₑ ^ 2) + (∫⁻ θ in S₄, ‖f θ‖ₑ ^ 2) + (∫⁻ θ in S₅, ‖f θ‖ₑ ^ 2) =
      ∫⁻ θ in Ioc 0 (2 * Real.pi), ‖f θ‖ₑ ^ 2 := by
    rw [← hU]
    rw [lintegral_union measurableSet_Ioc hD12345]
    rw [lintegral_union measurableSet_Ioc hD1234]
    rw [lintegral_union measurableSet_Ioc hD123]
    rw [lintegral_union measurableSet_Ioc hD12]
  have h10W : (10 : ℝ≥0∞) * W ≤ ENNReal.ofReal C := by
    have hW_eq : ENNReal.ofReal W.toReal = W := ENNReal.ofReal_toReal (ne_of_lt hW_lt)
    calc (10 : ℝ≥0∞) * W
        = ENNReal.ofReal (10 * W.toReal) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, hW_eq]
      _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (by simp [C])
  calc ∫⁻ p : ℝ × ℝ,
        ENNReal.ofReal (‖ext f !₂[p.1, p.2]‖ ^ 2 * (1 + p.1 ^ 2 + p.2 ^ 2) ^ (-s))
      ≤ ∫⁻ p : ℝ × ℝ, 5 * (F S₁ p + F S₂ p + F S₃ p + F S₄ p + F S₅ p) :=
        lintegral_mono hpointwise
    _ = 5 * (∫⁻ p : ℝ × ℝ, F S₁ p + F S₂ p + F S₃ p + F S₄ p + F S₅ p) := by
        apply lintegral_const_mul
        exact ((((hA_meas S₁ (hf_int.mono_set hsub1)).add (hA_meas S₂ (hf_int.mono_set hsub2))).add
          (hA_meas S₃ (hf_int.mono_set hsub3))).add (hA_meas S₄ (hf_int.mono_set hsub4))).add
          (hA_meas S₅ (hf_int.mono_set hsub5))
    _ = 5 * ((∫⁻ p : ℝ × ℝ, F S₁ p) + (∫⁻ p : ℝ × ℝ, F S₂ p) +
          (∫⁻ p : ℝ × ℝ, F S₃ p) + (∫⁻ p : ℝ × ℝ, F S₄ p) + (∫⁻ p : ℝ × ℝ, F S₅ p)) := by
        congr 1
        have hF1 : Measurable (F S₁) := hA_meas S₁ (hf_int.mono_set hsub1)
        have hF2 : Measurable (F S₂) := hA_meas S₂ (hf_int.mono_set hsub2)
        have hF3 : Measurable (F S₃) := hA_meas S₃ (hf_int.mono_set hsub3)
        have hF4 : Measurable (F S₄) := hA_meas S₄ (hf_int.mono_set hsub4)
        rw [lintegral_add_left (show Measurable (fun p => F S₁ p + F S₂ p + F S₃ p + F S₄ p) from
          ((hF1.add hF2).add hF3).add hF4)]
        rw [lintegral_add_left (show Measurable (fun p => F S₁ p + F S₂ p + F S₃ p) from
          (hF1.add hF2).add hF3)]
        rw [lintegral_add_left (show Measurable (fun p => F S₁ p + F S₂ p) from hF1.add hF2)]
        rw [lintegral_add_left hF1]
    _ ≤ 5 * (W * (2 * ∫⁻ θ in S₁, ‖f θ‖ₑ ^ 2) + W * (2 * ∫⁻ θ in S₂, ‖f θ‖ₑ ^ 2) +
          W * (2 * ∫⁻ θ in S₃, ‖f θ‖ₑ ^ 2) + W * (2 * ∫⁻ θ in S₄, ‖f θ‖ₑ ^ 2) +
          W * (2 * ∫⁻ θ in S₅, ‖f θ‖ₑ ^ 2)) := by
        gcongr
    _ = (10 * W) * ((∫⁻ θ in S₁, ‖f θ‖ₑ ^ 2) + (∫⁻ θ in S₂, ‖f θ‖ₑ ^ 2) +
          (∫⁻ θ in S₃, ‖f θ‖ₑ ^ 2) + (∫⁻ θ in S₄, ‖f θ‖ₑ ^ 2) + (∫⁻ θ in S₅, ‖f θ‖ₑ ^ 2)) := by
        ring
    _ = (10 * W) * ∫⁻ θ in Ioc 0 (2 * Real.pi), ‖f θ‖ₑ ^ 2 := by rw [hsum_Ioc]
    _ ≤ ENNReal.ofReal C * ∫⁻ θ in Ioc 0 (2 * Real.pi), ‖f θ‖ₑ ^ 2 := by gcongr
