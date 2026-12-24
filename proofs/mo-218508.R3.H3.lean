import OMAReductions.R_mo_218508_R3

-- Step mo-218508.R3.H3: hypothesis H3 of reduction mo-218508.R3
-- Credit: @para1lel

namespace MO218508H3

noncomputable section

open Set Real MeasureTheory Filter Topology Complex
open scoped FourierTransform ComplexInnerProductSpace NNReal ENNReal

/-! ### Section 1: L1-L2 Plancherel, Parseval, and Shift-Difference Identity -/

/-- For an L1 cap L2 function on a finite-dimensional real inner product space,
the L2 Fourier transform agrees a.e. with the pointwise L1 Fourier integral. -/
private lemma fourier_toLp_ae_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {f : E → ℂ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    ((𝓕 (hf2.toLp f) : Lp (α := E) ℂ 2 volume) : E → ℂ) =ᵐ[volume] 𝓕 f := by
  set F : Lp (α := E) ℂ 2 volume := hf2.toLp f
  set G : Lp (α := E) ℂ 2 volume := 𝓕 F
  have hG_loc : LocallyIntegrable (G : E → ℂ) volume :=
    (Lp.memLp G).locallyIntegrable (by norm_num)
  have hFf_cont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf1
  have hFf_loc : LocallyIntegrable (𝓕 f) volume := hFf_cont.locallyIntegrable
  suffices hdiff : ((G : E → ℂ) - 𝓕 f) =ᵐ[volume] 0 by
    filter_upwards [hdiff] with x hx
    exact sub_eq_zero.mp hx
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (hG_loc.sub hFf_loc) ?_
  intro g hg_smth hg_cpt
  let ψ : SchwartzMap E ℂ :=
    (hg_cpt.comp_left rfl).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg_smth)
  have hψ_apply : ∀ x, ψ x = (g x : ℂ) := fun _ => rfl
  have h1 : ∫ x, g x • (G x : ℂ) = (G : TemperedDistribution E ℂ) ψ := by
    rw [Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [hψ_apply, Complex.real_smul]
  have h2 : (G : TemperedDistribution E ℂ) ψ = (F : TemperedDistribution E ℂ) (𝓕 ψ) := by
    rw [← Lp.fourier_toTemperedDistribution_eq F]
    rfl
  have h3 : (F : TemperedDistribution E ℂ) (𝓕 ψ) = ∫ x, (𝓕 (ψ : E → ℂ) x) * f x := by
    rw [Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [hf2.coeFn_toLp] with x hx
    rw [hx, SchwartzMap.fourier_coe]
    simp
  have h4 : ∫ x, (𝓕 (ψ : E → ℂ) x) * f x = ∫ x, (ψ x) * (𝓕 f x) := by
    let L : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
      LinearMap.mk₂ ℝ (fun x y : E => @inner ℝ E _ x y)
        (fun _ _ _ => inner_add_left _ _ _) (fun _ _ _ => inner_smul_left _ _ _)
        (fun _ _ _ => inner_add_right _ _ _) (fun _ _ _ => inner_smul_right _ _ _)
    have hL : Continuous fun p : E × E => L p.1 p.2 := continuous_inner
    have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (e := Real.fourierChar) (μ := (volume : Measure E)) (ν := (volume : Measure E))
      (L := L) Real.continuous_fourierChar hL (ψ.integrable) hf1
    have hsymm : L.flip = L := by
      ext x y; exact real_inner_comm x y
    rw [hsymm] at hflip
    simpa only [Real.fourier_eq, VectorFourier.fourierIntegral, smul_eq_mul, L,
      LinearMap.mk₂_apply] using hflip
  have h5 : ∫ x, (ψ x) * (𝓕 f x) = ∫ x, g x • (𝓕 f x) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [hψ_apply, Complex.real_smul]
  have hG_int : Integrable (fun x => g x • (G x : ℂ)) := by
    have hmem : Integrable (fun x => (ψ x) * (G x : ℂ)) := by
      have hψ2 : MemLp (ψ : E → ℂ) 2 volume := ψ.memLp 2 volume
      exact hψ2.integrable_mul (Lp.memLp G)
    simpa [hψ_apply, Complex.real_smul] using hmem
  have hFf_int : Integrable (fun x => g x • (𝓕 f x)) := by
    exact (hg_smth.continuous.smul hFf_cont).integrable_of_hasCompactSupport
      (hg_cpt.smul_right)
  have hsub : (fun x => g x • ((G : E → ℂ) - 𝓕 f) x) =
      (fun x => g x • (G x : ℂ) - g x • (𝓕 f x)) := by
    ext x; simp [smul_sub]
  rw [hsub, integral_sub hG_int hFf_int, h1, h2, h3, h4, h5, sub_self]

/-- Plancherel identity for L1 cap L2 functions. -/
private lemma plancherel_L1_L2 {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {f : E → ℂ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    MemLp (𝓕 f) 2 volume ∧ Integrable (fun y => ‖𝓕 f y‖ ^ 2) volume ∧
      (∫ y, ‖𝓕 f y‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  have hae := fourier_toLp_ae_eq hf1 hf2
  set F : Lp (α := E) ℂ 2 volume := hf2.toLp f
  set G : Lp (α := E) ℂ 2 volume := 𝓕 F
  have hFf2 : MemLp (𝓕 f) 2 volume := (Lp.memLp G).ae_eq hae
  have hnorm : ‖G‖ = ‖F‖ := Lp.norm_fourier_eq F
  have hsq : ‖G‖ ^ 2 = ‖F‖ ^ 2 := congrArg (· ^ 2) hnorm
  have hGsq : ‖G‖ ^ 2 = ∫ y, ‖(G : E → ℂ) y‖ ^ 2 := by
    have hre := congrArg Complex.re (L2.inner_def G G)
    rw [inner_self_eq_norm_sq_to_K] at hre
    simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
    rw [hre, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (L2.integrable_inner G G)]
    congr 1; ext y; simp [← Complex.ofReal_pow]
  have hFsq : ‖F‖ ^ 2 = ∫ x, ‖(F : E → ℂ) x‖ ^ 2 := by
    have hre := congrArg Complex.re (L2.inner_def F F)
    rw [inner_self_eq_norm_sq_to_K] at hre
    simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
    rw [hre, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (L2.integrable_inner F F)]
    congr 1; ext x; simp [← Complex.ofReal_pow]
  have hGeq : ∫ y, ‖(G : E → ℂ) y‖ ^ 2 = ∫ y, ‖𝓕 f y‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with y hy
    simp only [hy]
  have hFeq : ∫ x, ‖(F : E → ℂ) x‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hf2.coeFn_toLp] with x hx
    change ‖(hf2.toLp f : E → ℂ) x‖ ^ 2 = ‖f x‖ ^ 2
    rw [hx]
  have hint_sq : Integrable (fun y => ‖𝓕 f y‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hFf2.aestronglyMeasurable).mp hFf2
  exact ⟨hFf2, hint_sq, by linarith⟩

/-- Parseval identity for L1 cap L2 functions. -/
private lemma parseval_L1_L2 {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {f g : E → ℂ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume)
    (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    Integrable (fun y => star (𝓕 f y) * 𝓕 g y) volume ∧
      (∫ y, star (𝓕 f y) * 𝓕 g y) = ∫ x, star (f x) * g x := by
  have haef := fourier_toLp_ae_eq hf1 hf2
  have haeg := fourier_toLp_ae_eq hg1 hg2
  set F : Lp (α := E) ℂ 2 volume := hf2.toLp f
  set G : Lp (α := E) ℂ 2 volume := hg2.toLp g
  set FF : Lp (α := E) ℂ 2 volume := 𝓕 F
  set GG : Lp (α := E) ℂ 2 volume := 𝓕 G
  have hinn : ⟪FF, GG⟫ = ⟪F, G⟫ := Lp.inner_fourier_eq F G
  rw [L2.inner_def, L2.inner_def] at hinn
  have hint_lhs : Integrable (fun y => star (𝓕 f y) * 𝓕 g y) volume := by
    have h1 : Integrable (fun y => ⟪(FF : E → ℂ) y, (GG : E → ℂ) y⟫) volume :=
      L2.integrable_inner (𝕜 := ℂ) FF GG
    refine h1.congr ?_
    filter_upwards [haef, haeg] with y hyf hyg
    rw [hyf, hyg, RCLike.inner_apply, mul_comm]
    rfl
  have heq_lhs : ∫ y, ⟪(FF : E → ℂ) y, (GG : E → ℂ) y⟫ =
      ∫ y, star (𝓕 f y) * 𝓕 g y := by
    refine integral_congr_ae ?_
    filter_upwards [haef, haeg] with y hyf hyg
    rw [hyf, hyg, RCLike.inner_apply, mul_comm]
    rfl
  have heq_rhs : ∫ x, ⟪(F : E → ℂ) x, (G : E → ℂ) x⟫ =
      ∫ x, star (f x) * g x := by
    refine integral_congr_ae ?_
    filter_upwards [hf2.coeFn_toLp, hg2.coeFn_toLp] with x hxf hxg
    change ⟪(hf2.toLp f : E → ℂ) x, (hg2.toLp g : E → ℂ) x⟫ = star (f x) * g x
    rw [hxf, hxg, RCLike.inner_apply, mul_comm]
    rfl
  exact ⟨hint_lhs, by rw [← heq_lhs, hinn, heq_rhs]⟩

/-- 1D Fourier transform of a left shift u(s + h). -/
private lemma fourier_comp_add_right_real (u : ℝ → ℂ) (h ξ : ℝ) :
    𝓕 (fun s : ℝ => u (s + h)) ξ =
      Complex.exp (↑(2 * π * ξ * h) * Complex.I) * 𝓕 u ξ := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  have hsub := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun s : ℝ => Complex.exp (↑(-2 * π * s * ξ) * Complex.I) • u (s + h)) (-h)
  rw [← hsub, ← integral_const_mul]
  congr 1; ext s
  simp only [smul_eq_mul, neg_add_cancel_right]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Shift-difference Plancherel identity on ℝ. -/
private lemma shift_diff_plancherel {u : ℝ → ℂ} (hu1 : Integrable u volume) (hu2 : MemLp u 2 volume)
    (h : ℝ) :
    (∫⁻ ξ : ℝ, ENNReal.ofReal ((1 - Real.cos (2 * π * ξ * h)) * ‖𝓕 u ξ‖ ^ 2)) =
      ENNReal.ofReal (1 / 2) * ∫⁻ s : ℝ, ENNReal.ofReal (‖u (s + h) - u s‖ ^ 2) := by
  let d : ℝ → ℂ := fun s => u (s + h) - u s
  have hshift1 : Integrable (fun s => u (s + h)) volume := hu1.comp_add_right h
  have hshift2 : MemLp (fun s => u (s + h)) 2 volume :=
    hu2.comp_measurePreserving (measurePreserving_add_right volume h)
  have hd1 : Integrable d volume := hshift1.sub hu1
  have hd2 : MemLp d 2 volume := hshift2.sub hu2
  have hFd : ∀ ξ, 𝓕 d ξ = (Complex.exp (↑(2 * π * ξ * h) * Complex.I) - 1) * 𝓕 u ξ := by
    intro ξ
    have hadd : 𝓕 d ξ = 𝓕 (fun s => u (s + h)) ξ - 𝓕 u ξ := by
      simp only [d, Real.fourier_real_eq_integral_exp_smul]
      have h1 : Integrable (fun v : ℝ => Complex.exp (↑(-2 * π * v * ξ) * Complex.I) • u (v + h)) := by
        refine Integrable.mono' (g := fun v => ‖u (v + h)‖) hshift1.norm ?_ ?_
        · exact (by fun_prop : Continuous fun v : ℝ => Complex.exp (↑(-2 * π * v * ξ) * Complex.I)).aestronglyMeasurable.smul
            hshift1.aestronglyMeasurable
        · filter_upwards with v
          rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
      have h2 : Integrable (fun v : ℝ => Complex.exp (↑(-2 * π * v * ξ) * Complex.I) • u v) := by
        refine Integrable.mono' (g := fun v => ‖u v‖) hu1.norm ?_ ?_
        · exact (by fun_prop : Continuous fun v : ℝ => Complex.exp (↑(-2 * π * v * ξ) * Complex.I)).aestronglyMeasurable.smul
            hu1.aestronglyMeasurable
        · filter_upwards with v
          rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
      rw [← integral_sub h1 h2]
      congr 1; ext v
      simp only [smul_eq_mul]
      ring
    rw [hadd, fourier_comp_add_right_real]
    ring
  have hnorm_d : ∀ ξ, ‖𝓕 d ξ‖ ^ 2 = 2 * (1 - Real.cos (2 * π * ξ * h)) * ‖𝓕 u ξ‖ ^ 2 := by
    intro ξ
    rw [hFd, norm_mul, mul_pow]
    congr 1
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sub_zero]
    have hcs := Real.cos_sq_add_sin_sq (2 * π * ξ * h)
    nlinarith
  obtain ⟨_, hFd_int, hpl⟩ := plancherel_L1_L2 hd1 hd2
  have hd_sq_int : Integrable (fun s => ‖d s‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hd2.aestronglyMeasurable).mp hd2
  have hFd_cont : Continuous (𝓕 d) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hd1
  have hFd_meas : Measurable (fun ξ : ℝ => ENNReal.ofReal (‖𝓕 d ξ‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp (hFd_cont.measurable.norm.pow_const 2)
  have hlhs_eq : ∫⁻ ξ : ℝ, ENNReal.ofReal ((1 - Real.cos (2 * π * ξ * h)) * ‖𝓕 u ξ‖ ^ 2) =
      ENNReal.ofReal (1 / 2) * ∫⁻ ξ : ℝ, ENNReal.ofReal (‖𝓕 d ξ‖ ^ 2) := by
    rw [← lintegral_const_mul _ hFd_meas]
    congr 1; ext ξ
    rw [hnorm_d, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1; ring
  rw [hlhs_eq]
  congr 1
  rw [← ofReal_integral_eq_lintegral_ofReal hFd_int (Filter.Eventually.of_forall fun _ => sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hd_sq_int (Filter.Eventually.of_forall fun _ => sq_nonneg _),
      hpl]

/-! ### Section 2: Pointwise Algebraic Bound on H(W, w) = ‖W‖^2 / w + w -/

private lemma delta_H_sq_le_real {r₁ r₂ w₁ w₂ : ℝ}
    (hr₁0 : 0 ≤ r₁) (hr₁ : r₁ ≤ w₁) (hr₂0 : 0 ≤ r₂) (hr₂ : r₂ ≤ w₂) :
    ((r₁ ^ 2 / w₁ + w₁) - (r₂ ^ 2 / w₂ + w₂)) ^ 2 ≤
      4 * (r₁ - r₂) ^ 2 + (w₁ - w₂) ^ 2 := by
  by_cases hw₁ : w₁ = 0
  · subst hw₁
    have hr1z : r₁ = 0 := by linarith
    subst hr1z
    by_cases hw₂ : w₂ = 0
    · subst hw₂
      have hr2z : r₂ = 0 := by linarith
      subst hr2z
      simp
    · have hw2p : 0 < w₂ := lt_of_le_of_ne (by linarith) (Ne.symm hw₂)
      simp only [zero_pow (by decide : 2 ≠ 0), zero_div, zero_add, zero_sub, neg_sq]
      have hdiv : r₂ ^ 2 / w₂ ≤ r₂ := by
        rw [div_le_iff₀ hw2p]; nlinarith
      have hdiv2 : (r₂ ^ 2 / w₂) ^ 2 ≤ r₂ ^ 2 := by
        have : 0 ≤ r₂ ^ 2 / w₂ := by positivity
        nlinarith
      have hcross : 2 * (r₂ ^ 2 / w₂) * w₂ = 2 * r₂ ^ 2 := by
        field_simp
      nlinarith
  · by_cases hw₂ : w₂ = 0
    · subst hw₂
      have hr2z : r₂ = 0 := by linarith
      subst hr2z
      have hw1p : 0 < w₁ := lt_of_le_of_ne (by linarith) (Ne.symm hw₁)
      simp only [zero_pow (by decide : 2 ≠ 0), zero_div, zero_add, sub_zero]
      have hdiv : r₁ ^ 2 / w₁ ≤ r₁ := by
        rw [div_le_iff₀ hw1p]; nlinarith
      have hdiv2 : (r₁ ^ 2 / w₁) ^ 2 ≤ r₁ ^ 2 := by
        have : 0 ≤ r₁ ^ 2 / w₁ := by positivity
        nlinarith
      have hcross : 2 * (r₁ ^ 2 / w₁) * w₁ = 2 * r₁ ^ 2 := by
        field_simp
      nlinarith
    · have hw1p : 0 < w₁ := lt_of_le_of_ne (by linarith) (Ne.symm hw₁)
      have hw2p : 0 < w₂ := lt_of_le_of_ne (by linarith) (Ne.symm hw₂)
      let a : ℝ := r₁ / w₁
      let b : ℝ := r₂ / w₂
      have ha0 : 0 ≤ a := div_nonneg hr₁0 hw1p.le
      have ha1 : a ≤ 1 := (div_le_one hw1p).mpr hr₁
      have hb0 : 0 ≤ b := div_nonneg hr₂0 hw2p.le
      have hb1 : b ≤ 1 := (div_le_one hw2p).mpr hr₂
      have hr1_eq : r₁ = a * w₁ := (div_mul_cancel₀ r₁ hw1p.ne').symm
      have hr2_eq : r₂ = b * w₂ := (div_mul_cancel₀ r₂ hw2p.ne').symm
      have hH1 : r₁ ^ 2 / w₁ + w₁ = w₁ * (1 + a ^ 2) := by
        rw [hr1_eq]; field_simp; ring
      have hH2 : r₂ ^ 2 / w₂ + w₂ = w₂ * (1 + b ^ 2) := by
        rw [hr2_eq]; field_simp; ring
      rw [hH1, hH2, hr1_eq, hr2_eq]
      let A : ℝ := a ^ 2 * (2 - a ^ 2)
      let C : ℝ := b ^ 2 * (2 - b ^ 2)
      let B : ℝ := 2 * (a ^ 2 + b ^ 2 + a ^ 2 * b ^ 2 - 4 * a * b)
      have hquad : 4 * (a * w₁ - b * w₂) ^ 2 + (w₁ - w₂) ^ 2 -
          (w₁ * (1 + a ^ 2) - w₂ * (1 + b ^ 2)) ^ 2 =
          A * w₁ ^ 2 + B * w₁ * w₂ + C * w₂ ^ 2 := by
        dsimp only [A, B, C]; ring
      suffices hnn : 0 ≤ A * w₁ ^ 2 + B * w₁ * w₂ + C * w₂ ^ 2 by linarith
      have hA : 0 ≤ A := mul_nonneg (sq_nonneg a) (by nlinarith)
      have hC : 0 ≤ C := mul_nonneg (sq_nonneg b) (by nlinarith)
      by_cases hB : 0 ≤ B
      · nlinarith [mul_nonneg hw1p.le hw2p.le]
      · push Not at hB
        let d : ℝ := (a - b) ^ 2
        let p : ℝ := a * b
        have hp0 : 0 ≤ p := mul_nonneg ha0 hb0
        have hp1 : p ≤ 1 := by nlinarith
        have hd0 : 0 ≤ d := sq_nonneg _
        have hB_rew : B = 2 * (d - p * (2 - p)) := by dsimp only [B, d, p]; ring
        have hd_lt : d < p * (2 - p) := by linarith
        have ha_pos : 0 < a := by
          by_contra ha_le
          have haz : a = 0 := by linarith
          have hpz : p = 0 := by dsimp only [p]; rw [haz, zero_mul]
          nlinarith
        have hA_pos : 0 < A := by
          dsimp only [A]
          have h1 : 0 < a ^ 2 := sq_pos_of_pos ha_pos
          have h2 : 0 < 2 - a ^ 2 := by nlinarith
          exact mul_pos h1 h2
        have hdisc_eq : 4 * A * C - B ^ 2 = 4 * d * (4 * p * (1 - p) - d) := by
          dsimp only [A, B, C, d, p]; ring
        have hinner : 0 ≤ 4 * p * (1 - p) - d := by
          by_cases hp5 : 5 * p ≤ 1
          · nlinarith only [hp0, hp1, hd_lt, hp5]
          · have hdp : d ≤ (1 - p) ^ 2 := by
              have hfac : (1 - p) ^ 2 - d = (1 - a ^ 2) * (1 - b ^ 2) := by
                dsimp only [d, p]; ring
              have h1a : 0 ≤ 1 - a ^ 2 := by nlinarith only [ha0, ha1]
              have h1b : 0 ≤ 1 - b ^ 2 := by nlinarith only [hb0, hb1]
              nlinarith only [hfac, h1a, h1b]
            nlinarith only [hp0, hp1, hp5, hdp]
        have hdisc : 0 ≤ 4 * A * C - B ^ 2 := by
          rw [hdisc_eq]; nlinarith only [hd0, hinner]
        have h4A : 0 ≤ 4 * A * (A * w₁ ^ 2 + B * w₁ * w₂ + C * w₂ ^ 2) := by
          have hid : 4 * A * (A * w₁ ^ 2 + B * w₁ * w₂ + C * w₂ ^ 2) =
              (2 * A * w₁ + B * w₂) ^ 2 + (4 * A * C - B ^ 2) * w₂ ^ 2 := by ring
          rw [hid]
          nlinarith only [hdisc, sq_nonneg (2 * A * w₁ + B * w₂), sq_nonneg w₂]
        nlinarith only [hA_pos, h4A]

private lemma delta_H_sq_le {W₁ W₂ : ℂ} {w₁ w₂ : ℝ}
    (h₁ : ‖W₁‖ ≤ w₁) (h₂ : ‖W₂‖ ≤ w₂) :
    ((‖W₁‖ ^ 2 / w₁ + w₁) - (‖W₂‖ ^ 2 / w₂ + w₂)) ^ 2 ≤
      4 * ‖W₁ - W₂‖ ^ 2 + (w₁ - w₂) ^ 2 := by
  have hreal := delta_H_sq_le_real (norm_nonneg W₁) h₁ (norm_nonneg W₂) h₂
  have htri : |‖W₁‖ - ‖W₂‖| ≤ ‖W₁ - W₂‖ := abs_norm_sub_norm_le W₁ W₂
  have hsq : (‖W₁‖ - ‖W₂‖) ^ 2 ≤ ‖W₁ - W₂‖ ^ 2 := by
    rw [← sq_abs (‖W₁‖ - ‖W₂‖)]
    exact pow_le_pow_left₀ (abs_nonneg _) htri 2
  linarith

/-! ### Section 3: Explicit 1D Integrals for Q(ξ, z) = ξ^2 / (1 + b^2 ξ^2 z^2) -/

private def Qker (b ξ z : ℝ) : ℝ := ξ ^ 2 / (1 + b ^ 2 * ξ ^ 2 * z ^ 2)

private lemma Qker_nonneg (b ξ z : ℝ) : 0 ≤ Qker b ξ z := by
  unfold Qker; positivity

/-- Exponential-cosine integral: ∫_0^∞ exp(-τ) (1 - cos(c τ)) dτ = c^2 / (1 + c^2). -/
private lemma exp_one_sub_cos_integral (c : ℝ) :
    ∫ τ in Ioi (0 : ℝ), Real.exp (-τ) * (1 - Real.cos (c * τ)) = c ^ 2 / (1 + c ^ 2) := by
  let F : ℝ → ℝ := fun τ =>
    -Real.exp (-τ) + Real.exp (-τ) * (Real.cos (c * τ) - c * Real.sin (c * τ)) / (1 + c ^ 2)
  have hdenom : 0 < 1 + c ^ 2 := by positivity
  have hderiv : ∀ τ ∈ Ici (0 : ℝ),
      HasDerivAt F (Real.exp (-τ) * (1 - Real.cos (c * τ))) τ := by
    intro τ _
    have hexp : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-τ)) τ :=
      ((Real.hasDerivAt_exp (-τ)).comp τ (hasDerivAt_neg τ)).congr_deriv (by ring)
    have hcos : HasDerivAt (fun x => Real.cos (c * x)) (-Real.sin (c * τ) * c) τ :=
      ((Real.hasDerivAt_cos (c * τ)).comp τ ((hasDerivAt_id τ).const_mul c)).congr_deriv (by ring)
    have hsin : HasDerivAt (fun x => Real.sin (c * x)) (Real.cos (c * τ) * c) τ :=
      ((Real.hasDerivAt_sin (c * τ)).comp τ ((hasDerivAt_id τ).const_mul c)).congr_deriv (by ring)
    have hcomb : HasDerivAt (fun x => Real.cos (c * x) - c * Real.sin (c * x))
        (-Real.sin (c * τ) * c - c * (Real.cos (c * τ) * c)) τ :=
      hcos.sub (hsin.const_mul c)
    have hfull := (hexp.neg).add ((hexp.mul hcomb).div_const (1 + c ^ 2))
    exact hfull.congr_deriv (by field_simp [hdenom.ne']; ring)
  have hint : IntegrableOn (fun τ => Real.exp (-τ) * (1 - Real.cos (c * τ))) (Ioi 0) := by
    refine (integrableOn_exp_neg_Ioi 0).const_mul 2 |>.mono' (by fun_prop) ?_
    filter_upwards with τ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-τ))]
    have hc1 := Real.neg_one_le_cos (c * τ)
    have hc2 := Real.cos_le_one (c * τ)
    have : |1 - Real.cos (c * τ)| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    nlinarith [Real.exp_pos (-τ)]
  have htend : Tendsto F atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun τ : ℝ => Real.exp (-τ)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    refine squeeze_zero_norm (f := F) (a := fun τ => (1 + (1 + |c|) / (1 + c ^ 2)) * Real.exp (-τ))
      ?_ (by simpa using hexp0.const_mul (1 + (1 + |c|) / (1 + c ^ 2)))
    intro τ
    dsimp only [F]
    have hexp_pos : 0 < Real.exp (-τ) := Real.exp_pos (-τ)
    have hcs : |Real.cos (c * τ) - c * Real.sin (c * τ)| ≤ 1 + |c| := by
      calc |Real.cos (c * τ) - c * Real.sin (c * τ)|
          ≤ |Real.cos (c * τ)| + |c * Real.sin (c * τ)| := abs_sub _ _
        _ = |Real.cos (c * τ)| + |c| * |Real.sin (c * τ)| := by rw [abs_mul]
        _ ≤ 1 + |c| * 1 := by
            gcongr
            · exact Real.abs_cos_le_one _
            · exact Real.abs_sin_le_one _
        _ = 1 + |c| := by ring
    rw [Real.norm_eq_abs]
    calc |-Real.exp (-τ) + Real.exp (-τ) * (Real.cos (c * τ) - c * Real.sin (c * τ)) / (1 + c ^ 2)|
        ≤ |-Real.exp (-τ)| + |Real.exp (-τ) * (Real.cos (c * τ) - c * Real.sin (c * τ)) / (1 + c ^ 2)| :=
          abs_add_le _ _
      _ = Real.exp (-τ) + Real.exp (-τ) * |Real.cos (c * τ) - c * Real.sin (c * τ)| / (1 + c ^ 2) := by
          rw [abs_neg, abs_of_pos hexp_pos, abs_div, abs_mul, abs_of_pos hexp_pos, abs_of_pos hdenom]
      _ ≤ Real.exp (-τ) + Real.exp (-τ) * (1 + |c|) / (1 + c ^ 2) := by
          gcongr
      _ = (1 + (1 + |c|) / (1 + c ^ 2)) * Real.exp (-τ) := by ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  dsimp only [F]
  simp only [neg_zero, Real.exp_zero, mul_zero, Real.cos_zero, Real.sin_zero, mul_zero,
    sub_zero, one_mul]
  field_simp
  ring

/-- Representation of Qker(b, ξ, z) as an exponential-cosine integral for b > 0, z ≠ 0. -/
private lemma Qker_eq_lintegral_exp_cos {b ξ z : ℝ} (hb : 0 < b) (hz : z ≠ 0) :
    ENNReal.ofReal (Qker b ξ z) =
      ENNReal.ofReal ((b * z) ^ 2)⁻¹ *
        ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-τ) * (1 - Real.cos (b * z * ξ * τ))) := by
  have hbz : 0 < (b * z) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hb.ne' hz)
  have hint : IntegrableOn (fun τ => Real.exp (-τ) * (1 - Real.cos (b * z * ξ * τ))) (Ioi 0) := by
    refine (integrableOn_exp_neg_Ioi 0).const_mul 2 |>.mono' (by fun_prop) ?_
    filter_upwards with τ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-τ))]
    have : |1 - Real.cos (b * z * ξ * τ)| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [Real.neg_one_le_cos (b * z * ξ * τ), Real.cos_le_one (b * z * ξ * τ)]
    nlinarith [Real.exp_pos (-τ)]
  have hnn : ∀ τ, 0 ≤ Real.exp (-τ) * (1 - Real.cos (b * z * ξ * τ)) := fun τ =>
    mul_nonneg (Real.exp_pos _).le (by linarith [Real.cos_le_one (b * z * ξ * τ)])
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn),
      exp_one_sub_cos_integral (b * z * ξ), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold Qker
  field_simp [hbz.ne']

/-- Integral of Qker(b, ξ, z) over z ∈ ℝ equals π |ξ| / b. -/
private lemma lintegral_Qker_z {b ξ : ℝ} (hb : 0 < b) :
    (∫⁻ z : ℝ, ENNReal.ofReal (Qker b ξ z)) = ENNReal.ofReal (π * |ξ| / b) := by
  by_cases hξ : ξ = 0
  · subst hξ; simp [Qker]
  · have ha : 0 < b * |ξ| := mul_pos hb (abs_pos.mpr hξ)
    have hcalc : ∫ z : ℝ, Qker b ξ z = π * |ξ| / b := by
      have hrew : (fun z : ℝ => Qker b ξ z) = fun z => ξ ^ 2 * (1 + (b * |ξ| * z) ^ 2)⁻¹ := by
        ext z; unfold Qker
        rw [div_eq_mul_inv, mul_pow, mul_pow, sq_abs]
      rw [hrew, integral_const_mul, Measure.integral_comp_mul_left (fun u => (1 + u ^ 2)⁻¹) (b * |ξ|),
          integral_univ_inv_one_add_sq, abs_inv, abs_of_pos ha, smul_eq_mul]
      have habs : ξ ^ 2 = |ξ| ^ 2 := (sq_abs ξ).symm
      rw [habs]
      field_simp [hb.ne', (abs_pos.mpr hξ).ne']
    have hint : Integrable (fun z : ℝ => Qker b ξ z) := by
      have hrew : (fun z : ℝ => Qker b ξ z) = fun z => ξ ^ 2 * (1 + (b * |ξ| * z) ^ 2)⁻¹ := by
        ext z; unfold Qker
        rw [div_eq_mul_inv, mul_pow, mul_pow, sq_abs]
      rw [hrew]
      exact (integrable_inv_one_add_sq.comp_mul_left' ha.ne').const_mul (ξ ^ 2)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall (Qker_nonneg b ξ)),
        hcalc]

/-- ∫_0^{π/2} du / (1 + c^2 sin^2 u) = π / (2 √(1 + c^2)). -/
private lemma integral_Ioo_inv_one_add_sq_sin (c : ℝ) :
    ∫ u in (0 : ℝ)..(π / 2), (1 + c ^ 2 * Real.sin u ^ 2)⁻¹ =
      π / (2 * Real.sqrt (1 + c ^ 2)) := by
  let A : ℝ := Real.sqrt (1 + c ^ 2)
  have h1c : 0 < 1 + c ^ 2 := by positivity
  have hA : 0 < A := Real.sqrt_pos.mpr h1c
  have hAsq : A ^ 2 = 1 + c ^ 2 := Real.sq_sqrt h1c.le
  let f : ℝ → ℝ := fun u => (1 + c ^ 2 * Real.sin u ^ 2)⁻¹
  let G : ℝ → ℝ := fun u => A⁻¹ * Real.arctan (A * Real.tan u)
  have hf_cont : Continuous f :=
    Continuous.inv₀ (by fun_prop) (fun u => by positivity)
  have hderiv : ∀ u ∈ Ico (0 : ℝ) (π / 2), HasDerivAt G (f u) u := by
    intro u hu
    have hcos_pos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩
    have htan : HasDerivAt Real.tan (1 / Real.cos u ^ 2) u :=
      Real.hasDerivAt_tan hcos_pos.ne'
    have hcomp := (Real.hasDerivAt_arctan (A * Real.tan u)).comp u (htan.const_mul A)
    have hG := hcomp.const_mul A⁻¹
    refine hG.congr_deriv ?_
    dsimp only [f]
    rw [Real.tan_eq_sin_div_cos]
    have hcs := Real.cos_sq_add_sin_sq u
    have hden1 : 1 + c ^ 2 * Real.sin u ^ 2 ≠ 0 := by positivity
    have hden2 : 1 + (A * (Real.sin u / Real.cos u)) ^ 2 ≠ 0 := by positivity
    field_simp [hA.ne', hcos_pos.ne', hden1, hden2]
    rw [hAsq]
    nlinarith
  have hftc_t : ∀ t ∈ Ioo (0 : ℝ) (π / 2), ∫ u in (0 : ℝ)..t, f u = G t := by
    intro t ht
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := G) (f' := f) (a := 0) (b := t)
      (fun u hu => hderiv u ⟨by rw [uIcc_of_le ht.1.le] at hu; exact hu.1,
        by rw [uIcc_of_le ht.1.le] at hu; exact lt_of_le_of_lt hu.2 ht.2⟩)
      (hf_cont.intervalIntegrable 0 t)
    have hG0 : G 0 = 0 := by simp [G]
    rw [heq, hG0, sub_zero]
  have htan_top : Tendsto Real.tan (𝓝[<] (π / 2)) atTop := by
    have hsin : Tendsto Real.sin (𝓝[<] (π / 2)) (𝓝 1) := by
      simpa [Real.sin_pi_div_two] using
        (Real.continuous_sin.continuousAt (x := π / 2)).tendsto.mono_left nhdsWithin_le_nhds
    have hcos : Tendsto Real.cos (𝓝[<] (π / 2)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa [Real.cos_pi_div_two] using
          (Real.continuous_cos.continuousAt (x := π / 2)).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (by linarith [Real.pi_pos] : (0 : ℝ) < π / 2)] with u hu
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩
    have hmul := Filter.Tendsto.pos_mul_atTop (by norm_num : (0 : ℝ) < 1) hsin (tendsto_inv_nhdsGT_zero.comp hcos)
    have htan_eq : Real.tan = fun x => Real.sin x * (Real.cos x)⁻¹ := by
      ext x; rw [Real.tan_eq_sin_div_cos, div_eq_mul_inv]
    rw [htan_eq]; exact hmul
  have htend_G : Tendsto G (𝓝[<] (π / 2)) (𝓝 (π / (2 * A))) := by
    have hAtan : Tendsto (fun u => A * Real.tan u) (𝓝[<] (π / 2)) atTop :=
      htan_top.const_mul_atTop hA
    have harc := (Real.tendsto_arctan_atTop.comp hAtan).mono_right nhdsWithin_le_nhds
    have hpi : A⁻¹ * (π / 2) = π / (2 * A) := by field_simp
    rw [← hpi]
    exact harc.const_mul A⁻¹
  have htend_int : Tendsto (fun t => ∫ u in (0 : ℝ)..t, f u) (𝓝[<] (π / 2))
      (𝓝 (∫ u in (0 : ℝ)..(π / 2), f u)) :=
    (intervalIntegral.continuous_primitive (fun a b => hf_cont.intervalIntegrable a b) 0).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hev : (fun t => ∫ u in (0 : ℝ)..t, f u) =ᶠ[𝓝[<] (π / 2)] G := by
    filter_upwards [Ioo_mem_nhdsLT (by linarith [Real.pi_pos] : (0 : ℝ) < π / 2)] with t ht
    exact hftc_t t ht
  exact tendsto_nhds_unique (htend_int.congr' hev) htend_G

/-- Angular integral bound for Qker: ∫_0^π Qker b (R cos u) (R sin u) du ≤ π / b. -/
private lemma angular_Qker_le {b : ℝ} (hb : 0 < b) (v : ℂ) :
    ∫ θ in Ioc (0 : ℝ) π, Qker b (v * Complex.exp (-(θ : ℂ) * Complex.I)).re
      (v * Complex.exp (-(θ : ℂ) * Complex.I)).im ≤ π / b := by
  by_cases hv : v = 0
  · subst hv
    simp only [zero_mul, Complex.zero_re, Complex.zero_im, Qker, zero_pow (by decide : 2 ≠ 0),
      zero_div, integral_zero]
    positivity
  · let R : ℝ := ‖v‖
    have hR : 0 < R := norm_pos_iff.mpr hv
    let α₀ : ℝ := Complex.arg v
    have hv_polar : v = (R : ℂ) * Complex.exp ((α₀ : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I v).symm
    let g : ℝ → ℝ := fun u => Qker b (R * Real.cos u) (R * Real.sin u)
    have hg_eq : ∀ θ : ℝ, Qker b (v * Complex.exp (-(θ : ℂ) * Complex.I)).re
        (v * Complex.exp (-(θ : ℂ) * Complex.I)).im = g (α₀ - θ) := by
      intro θ
      have hmul : v * Complex.exp (-(θ : ℂ) * Complex.I) =
          (R : ℂ) * Complex.exp (((α₀ - θ : ℝ) : ℂ) * Complex.I) := by
        rw [hv_polar, mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [hmul]
      simp only [g, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero]
    have hg_per : Function.Periodic g π := by
      intro u
      simp only [g, Qker, Real.cos_add_pi, Real.sin_add_pi, mul_neg, neg_sq]
    have hstep1 : ∫ θ in Ioc (0 : ℝ) π, Qker b (v * Complex.exp (-(θ : ℂ) * Complex.I)).re
        (v * Complex.exp (-(θ : ℂ) * Complex.I)).im = ∫ u in (0 : ℝ)..π, g u := by
      simp_rw [hg_eq]
      rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
      rw [intervalIntegral.integral_comp_sub_left g α₀]
      have hper_eq := hg_per.intervalIntegral_add_eq (α₀ - π) 0
      simpa [sub_add_cancel] using hper_eq
    rw [hstep1]
    -- Symmetrize cos^2 and sin^2 via shift by π/2
    let c : ℝ := b * R ^ 2 / 2
    have hsin2 : ∀ u, Qker b (R * Real.cos u) (R * Real.sin u) =
        R ^ 2 * Real.cos u ^ 2 * (1 + c ^ 2 * Real.sin (2 * u) ^ 2)⁻¹ := by
      intro u
      simp only [Qker, c, div_eq_mul_inv, Real.sin_two_mul]
      congr 1; · ring
      congr 1; ring
    have hshift : ∫ u in (0 : ℝ)..π, g u = ∫ u in (0 : ℝ)..π, g (u + π / 2) := by
      have h1 := intervalIntegral.integral_comp_add_right g (π / 2) (a := 0) (b := π)
      have h2 := hg_per.intervalIntegral_add_eq (π / 2) 0
      rw [zero_add, add_comm π (π / 2)] at h1
      rw [zero_add] at h2
      exact (h1.trans h2).symm
    have hg_sum : ∀ u, g u + g (u + π / 2) = R ^ 2 * (1 + c ^ 2 * Real.sin (2 * u) ^ 2)⁻¹ := by
      intro u
      dsimp only [g]
      rw [hsin2 u, hsin2 (u + π / 2)]
      have hcos_sh : Real.cos (u + π / 2) = -Real.sin u := Real.cos_add_pi_div_two u
      have hsin_sh : Real.sin (2 * (u + π / 2)) = -Real.sin (2 * u) := by
        rw [show 2 * (u + π / 2) = 2 * u + π by ring, Real.sin_add_pi]
      rw [hcos_sh, hsin_sh, neg_sq, neg_sq]
      have hcs := Real.cos_sq_add_sin_sq u
      linear_combination (R ^ 2 * (1 + c ^ 2 * Real.sin (2 * u) ^ 2)⁻¹) * hcs
    have hcont_g : Continuous g := by
      dsimp only [g, Qker]
      refine Continuous.div (by fun_prop) (by fun_prop) (fun u => by positivity)
    have havg : 2 * ∫ u in (0 : ℝ)..π, g u =
        R ^ 2 * ∫ u in (0 : ℝ)..π, (1 + c ^ 2 * Real.sin (2 * u) ^ 2)⁻¹ := by
      have hadd : (∫ u in (0 : ℝ)..π, g u) + (∫ u in (0 : ℝ)..π, g (u + π / 2)) =
          ∫ u in (0 : ℝ)..π, (g u + g (u + π / 2)) :=
        (intervalIntegral.integral_add (hcont_g.intervalIntegrable _ _)
          ((hcont_g.comp (continuous_add_const _)).intervalIntegrable _ _)).symm
      rw [← hshift] at hadd
      simp_rw [hg_sum] at hadd
      rw [intervalIntegral.integral_const_mul] at hadd
      linarith
    -- Compute ∫_0^π (1 + c^2 sin^2(2u))⁻¹ du = π / √(1 + c^2)
    have h2u : ∫ u in (0 : ℝ)..π, (1 + c ^ 2 * Real.sin (2 * u) ^ 2)⁻¹ =
        π / Real.sqrt (1 + c ^ 2) := by
      let h : ℝ → ℝ := fun x => (1 + c ^ 2 * Real.sin x ^ 2)⁻¹
      have hcont_h : Continuous h :=
        Continuous.inv₀ (by fun_prop) (fun x => by positivity)
      have hper_h : Function.Periodic h π := by
        intro x; simp only [h, Real.sin_add_pi, neg_sq]
      have hcomp := intervalIntegral.integral_comp_mul_left h (show (2 : ℝ) ≠ 0 by norm_num) (a := 0) (b := π)
      have hsplit : ∫ x in (0 : ℝ)..(2 * π), h x = 2 * ∫ x in (0 : ℝ)..π, h x := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hcont_h.intervalIntegrable 0 π) (hcont_h.intervalIntegrable π (2 * π))]
        have hsh : ∫ x in π..(2 * π), h x = ∫ x in (0 : ℝ)..π, h x := by
          have := hper_h.intervalIntegral_add_eq π 0
          simpa [two_mul] using this
        rw [hsh]; ring
      have hhalf : ∫ x in (0 : ℝ)..π, h x = 2 * ∫ x in (0 : ℝ)..(π / 2), h x := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hcont_h.intervalIntegrable 0 (π / 2)) (hcont_h.intervalIntegrable (π / 2) π)]
        have hsym : ∫ x in (π / 2)..π, h x = ∫ x in (0 : ℝ)..(π / 2), h x := by
          have hcomp2 := intervalIntegral.integral_comp_sub_left h π (a := 0) (b := π / 2)
          have heq : (fun x => h (π - x)) = h := by
            ext x; simp only [h, Real.sin_pi_sub]
          rw [heq] at hcomp2
          simpa [show π - π / 2 = π / 2 by ring, sub_zero] using hcomp2.symm
        rw [hsym]; ring
      have hoo : ∫ x in (0 : ℝ)..(π / 2), h x = π / (2 * Real.sqrt (1 + c ^ 2)) :=
        integral_Ioo_inv_one_add_sq_sin c
      simp only [mul_zero, smul_eq_mul] at hcomp
      change ∫ u in (0 : ℝ)..π, h (2 * u) = _
      rw [hcomp, hsplit, hhalf, hoo]
      ring
    have hval : ∫ u in (0 : ℝ)..π, g u = R ^ 2 * π / (2 * Real.sqrt (1 + c ^ 2)) := by
      rw [h2u] at havg
      have hring : R ^ 2 * (π / Real.sqrt (1 + c ^ 2)) =
          2 * (R ^ 2 * π / (2 * Real.sqrt (1 + c ^ 2))) := by ring
      linarith
    rw [hval]
    have hc_pos : 0 < c := by dsimp only [c]; positivity
    have hsqrt_ge : c ≤ Real.sqrt (1 + c ^ 2) :=
      calc c = Real.sqrt (c ^ 2) := (Real.sqrt_sq hc_pos.le).symm
        _ ≤ Real.sqrt (1 + c ^ 2) := Real.sqrt_le_sqrt (by linarith)
    have hden_pos : 0 < 2 * Real.sqrt (1 + c ^ 2) := by positivity
    rw [div_le_div_iff₀ hden_pos hb]
    have hc_eq : 2 * c = b * R ^ 2 := by dsimp only [c]; ring
    nlinarith [Real.pi_pos]

/-! ### Section 4: Geometric Setup for Compact K and Weighted Plancherel Estimate -/

private def pRot (θ s u : ℝ) : ℝ × ℝ :=
  (s * Real.cos θ - u * Real.sin θ, s * Real.sin θ + u * Real.cos θ)

private def fK (K : Set (ℝ × ℝ)) (θ s u : ℝ) : ℝ :=
  K.indicator (fun _ => (1 : ℝ)) (pRot θ s u)

private def wK (K : Set (ℝ × ℝ)) (θ s : ℝ) : ℝ :=
  ∫ u : ℝ, fK K θ s u

private def gK (K : Set (ℝ × ℝ)) (θ s d : ℝ) : ℝ :=
  ∫ u : ℝ, fK K θ s u * fK K θ s (u + d)

private def aK (K : Set (ℝ × ℝ)) (θ s d : ℝ) : ℝ :=
  gK K θ s d / wK K θ s

private def WK (K : Set (ℝ × ℝ)) (θ s z : ℝ) : ℂ :=
  𝓕 (fun u : ℝ => (fK K θ s u : ℂ)) z

private def HK (K : Set (ℝ × ℝ)) (θ s z : ℝ) : ℝ :=
  ‖WK K θ s z‖ ^ 2 / wK K θ s + wK K θ s

private def wHat (K : Set (ℝ × ℝ)) (θ ξ : ℝ) : ℂ :=
  𝓕 (fun s : ℝ => (wK K θ s : ℂ)) ξ

private def WHat (K : Set (ℝ × ℝ)) (θ ξ z : ℝ) : ℂ :=
  𝓕 (fun s : ℝ => WK K θ s z) ξ

private def HHat (K : Set (ℝ × ℝ)) (θ ξ z : ℝ) : ℂ :=
  𝓕 (fun s : ℝ => (HK K θ s z : ℂ)) ξ

private def aHat (K : Set (ℝ × ℝ)) (θ ξ d : ℝ) : ℂ :=
  𝓕 (fun s : ℝ => (aK K θ s d : ℂ)) ξ

private def fC (K : Set (ℝ × ℝ)) (x : ℂ) : ℂ :=
  (K.indicator (fun _ => (1 : ℝ)) (x.re, x.im) : ℂ)

private lemma pRot_eq_complex (θ s u : ℝ) :
    let z : ℂ := ((s : ℂ) + (u : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I)
    pRot θ s u = (z.re, z.im) := by
  intro z
  simp only [pRot, z, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ext <;> ring

private lemma pRot_sq_norm (θ s u : ℝ) :
    (pRot θ s u).1 ^ 2 + (pRot θ s u).2 ^ 2 = s ^ 2 + u ^ 2 := by
  simp only [pRot]
  have hcs := Real.cos_sq_add_sin_sq θ
  nlinarith [sq_nonneg s, sq_nonneg u]

private lemma exists_radius_of_isCompact {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x ∈ K, x.1 ^ 2 + x.2 ^ 2 ≤ M ^ 2 := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ × ℝ)
  refine ⟨max 1 (2 * |R|), le_max_left _ _, fun x hx => ?_⟩
  have hmem : dist x 0 ≤ R := Metric.mem_closedBall.mp (hR hx)
  rw [dist_zero_right] at hmem
  have h1 : |x.1| ≤ R := (le_max_left _ _).trans hmem
  have h2 : |x.2| ≤ R := (le_max_right _ _).trans hmem
  have hR0 : 0 ≤ R := (abs_nonneg x.1).trans h1
  have hM : 2 * R ≤ max 1 (2 * |R|) := by
    rw [abs_of_nonneg hR0]; exact le_max_right _ _
  have hx1 : x.1 ^ 2 ≤ R ^ 2 := by rw [← sq_abs x.1]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hx2 : x.2 ^ 2 ≤ R ^ 2 := by rw [← sq_abs x.2]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  nlinarith

private lemma fK_nonneg (K : Set (ℝ × ℝ)) (θ s u : ℝ) : 0 ≤ fK K θ s u := by
  unfold fK; by_cases h : pRot θ s u ∈ K <;> simp [h]

private lemma fK_le_one (K : Set (ℝ × ℝ)) (θ s u : ℝ) : fK K θ s u ≤ 1 := by
  unfold fK; by_cases h : pRot θ s u ∈ K <;> simp [h]

private lemma fK_eq_zero_of_abs_gt {K : Set (ℝ × ℝ)} {M : ℝ} (hM : 0 ≤ M)
    (hKM : ∀ x ∈ K, x.1 ^ 2 + x.2 ^ 2 ≤ M ^ 2) {θ s u : ℝ} (h : M < |s| ∨ M < |u|) :
    fK K θ s u = 0 := by
  unfold fK
  apply Set.indicator_of_notMem
  intro hmem
  have hle := hKM _ hmem
  rw [pRot_sq_norm] at hle
  rcases h with hs | hu
  · have : M ^ 2 < s ^ 2 := by rw [← sq_abs s]; nlinarith
    nlinarith [sq_nonneg u]
  · have : M ^ 2 < u ^ 2 := by rw [← sq_abs u]; nlinarith
    nlinarith [sq_nonneg s]

private lemma measurable_fK {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    Measurable (fun q : ℝ × ℝ × ℝ => fK K q.1 q.2.1 q.2.2) := by
  unfold fK
  have hcont : Continuous (fun q : ℝ × ℝ × ℝ => pRot q.1 q.2.1 q.2.2) := by
    unfold pRot; fun_prop
  exact (measurable_const.indicator hK.isClosed.measurableSet).comp hcont.measurable

private lemma integrable_of_bounded_support {E : Type*} [NormedAddCommGroup E]
    {F : ℝ → E} (hmeas : AEStronglyMeasurable F volume) {M C : ℝ} (_hM : 0 ≤ M)
    (hsupp : ∀ x, M < |x| → F x = 0) (hbdd : ∀ x, ‖F x‖ ≤ C) :
    Integrable F ∧ MemLp F 2 volume := by
  have hsub : ∀ x, x ∉ Icc (-M) M → F x = 0 := fun x hx =>
    hsupp x (by rw [mem_Icc] at hx; by_contra h; push Not at h; exact hx (abs_le.mp h))
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hmem2 : MemLp F 2 volume := by
    refine MemLp.mono' (g := (Icc (-M) M).indicator (fun _ => max C 0)) ?_ hmeas ?_
    · exact memLp_indicator_const 2 measurableSet_Icc (max C 0) (Or.inr measure_Icc_lt_top.ne)
    · filter_upwards with x
      by_cases hx : x ∈ Icc (-M) M
      · simp only [Set.indicator_of_mem hx]; exact (hbdd x).trans (le_max_left _ _)
      · rw [Set.indicator_of_notMem hx, hsub x hx, norm_zero]
  have hint : Integrable F := by
    refine Integrable.mono' (g := (Icc (-M) M).indicator (fun _ => max C 0)) ?_ hmeas ?_
    · exact integrable_indicator_iff measurableSet_Icc |>.mpr
        (integrableOn_const (hs := measure_Icc_lt_top.ne))
    · filter_upwards with x
      by_cases hx : x ∈ Icc (-M) M
      · simp only [Set.indicator_of_mem hx]; exact (hbdd x).trans (le_max_left _ _)
      · rw [Set.indicator_of_notMem hx, hsub x hx, norm_zero]
  exact ⟨hint, hmem2⟩

private lemma wK_bounds {K : Set (ℝ × ℝ)} (hK : IsCompact K) {M : ℝ} (hM : 0 ≤ M)
    (hKM : ∀ x ∈ K, x.1 ^ 2 + x.2 ^ 2 ≤ M ^ 2) (θ s : ℝ) :
    0 ≤ wK K θ s ∧ wK K θ s ≤ 2 * M ∧ (M < |s| → wK K θ s = 0) := by
  have h1 : 0 ≤ wK K θ s := integral_nonneg (fK_nonneg K θ s)
  have h2 : wK K θ s ≤ 2 * M := by
    have hle : ∀ u, fK K θ s u ≤ (Icc (-M) M).indicator (fun _ => (1 : ℝ)) u := by
      intro u
      by_cases hu : u ∈ Icc (-M) M
      · simp only [Set.indicator_of_mem hu]; exact fK_le_one K θ s u
      · rw [Set.indicator_of_notMem hu]
        have hgt : M < |u| := by
          rw [mem_Icc] at hu; by_contra h; push Not at h
          exact hu ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩
        rw [fK_eq_zero_of_abs_gt hM hKM (Or.inr hgt)]
    have hf_int : Integrable (fK K θ s) := by
      have hm : Measurable (fK K θ s) :=
        (measurable_fK hK).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      exact (integrable_of_bounded_support hm.aestronglyMeasurable hM
        (fun u hu => fK_eq_zero_of_abs_gt hM hKM (Or.inr hu))
        (fun u => by rw [Real.norm_eq_abs, abs_of_nonneg (fK_nonneg K θ s u)]; exact fK_le_one K θ s u)).1
    have hind_int : Integrable ((Icc (-M) M).indicator (fun _ => (1 : ℝ))) :=
      (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (hs := measure_Icc_lt_top.ne))
    calc wK K θ s ≤ ∫ u, (Icc (-M) M).indicator (fun _ => (1 : ℝ)) u :=
          integral_mono hf_int hind_int hle
      _ = volume.real (Icc (-M) M) := by rw [integral_indicator_const _ measurableSet_Icc]; simp
      _ = 2 * M := by rw [Real.volume_real_Icc_of_le (by linarith)]; ring
  have h3 : M < |s| → wK K θ s = 0 := by
    intro hs
    unfold wK
    have : fK K θ s = 0 := by ext u; exact fK_eq_zero_of_abs_gt hM hKM (Or.inl hs)
    simp only [this, Pi.zero_apply, integral_zero]
  exact ⟨h1, h2, h3⟩

private lemma WK_norm_le_wK (K : Set (ℝ × ℝ)) (θ s z : ℝ) :
    ‖WK K θ s z‖ ≤ wK K θ s := by
  unfold WK wK
  rw [Real.fourier_real_eq]
  calc ‖∫ u : ℝ, Real.fourierChar (-(u * z)) • (fK K θ s u : ℂ)‖
      ≤ ∫ u : ℝ, ‖Real.fourierChar (-(u * z)) • (fK K θ s u : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ u : ℝ, fK K θ s u := by
        congr 1; ext u
        rw [Circle.norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fK_nonneg K θ s u)]

private lemma HK_bounds {K : Set (ℝ × ℝ)} (hK : IsCompact K) {M : ℝ} (hM : 0 ≤ M)
    (hKM : ∀ x ∈ K, x.1 ^ 2 + x.2 ^ 2 ≤ M ^ 2) (θ s z : ℝ) :
    0 ≤ HK K θ s z ∧ HK K θ s z ≤ 4 * M ∧ (M < |s| → HK K θ s z = 0) := by
  obtain ⟨hw0, hwM, hwz⟩ := wK_bounds hK hM hKM θ s
  have hW := WK_norm_le_wK K θ s z
  have h1 : 0 ≤ HK K θ s z := by unfold HK; positivity
  have h2 : HK K θ s z ≤ 2 * wK K θ s := by
    unfold HK
    by_cases hw : wK K θ s = 0
    · simp [hw]
    · have hwp : 0 < wK K θ s := lt_of_le_of_ne hw0 (Ne.symm hw)
      have : ‖WK K θ s z‖ ^ 2 / wK K θ s ≤ wK K θ s := by
        rw [div_le_iff₀ hwp]; nlinarith [norm_nonneg (WK K θ s z)]
      linarith
  have h3 : M < |s| → HK K θ s z = 0 := by
    intro hs
    have h0 := hwz hs
    unfold HK; simp [h0]
  exact ⟨h1, by linarith, h3⟩

/-- Rotation + 2D Fubini identity: WHat K θ ξ z = 𝓕 (fC K) ((ξ + z I) * exp(θ I)). -/
private lemma WHat_eq_fourier2D {K : Set (ℝ × ℝ)} (hK : IsCompact K) (θ ξ z : ℝ) :
    WHat K θ ξ z = 𝓕 (fC K) (((ξ : ℂ) + (z : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  obtain ⟨M, hM, hKM⟩ := exists_radius_of_isCompact hK
  have hM0 : 0 ≤ M := by linarith
  -- Linear isometry on ℂ: multiplication by exp(θ I)
  let rot : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toLinearEquiv :=
        { toFun := fun x => x * Complex.exp ((θ : ℂ) * Complex.I)
          invFun := fun x => x * Complex.exp (-(θ : ℂ) * Complex.I)
          map_add' := fun x y => add_mul _ _ _
          map_smul' := fun r x => by simp [Complex.real_smul, mul_assoc]
          left_inv := fun x => by
            dsimp only; rw [mul_assoc, ← Complex.exp_add]; simp
          right_inv := fun x => by
            dsimp only; rw [mul_assoc, ← Complex.exp_add]; simp }
      norm_map' := fun x => by
        simp [Complex.norm_exp_ofReal_mul_I] }
  have hrot_fourier := Real.fourier_comp_linearIsometry rot (fC K) ((ξ : ℂ) + (z : ℂ) * Complex.I)
  change WHat K θ ξ z = 𝓕 (fC K) (rot ((ξ : ℂ) + (z : ℂ) * Complex.I))
  rw [← hrot_fourier]
  -- Unfold 𝓕 on ℂ via Complex.volume_preserving_equiv_real_prod and Fubini on ℝ × ℝ
  rw [Real.fourier_eq]
  have hmp := Complex.volume_preserving_equiv_real_prod.symm
  rw [← hmp.integral_comp']
  have hrew : (fun q : ℝ × ℝ =>
      Real.fourierChar (-inner ℝ (Complex.measurableEquivRealProd.symm q) ((ξ : ℂ) + (z : ℂ) * Complex.I)) •
        (fC K ∘ rot) (Complex.measurableEquivRealProd.symm q)) =
      fun q : ℝ × ℝ =>
        Complex.exp (↑(-2 * π * q.1 * ξ) * Complex.I) *
          (Complex.exp (↑(-2 * π * q.2 * z) * Complex.I) * (fK K θ q.1 q.2 : ℂ)) := by
    ext ⟨s, u⟩
    simp only [Function.comp_apply, Complex.measurableEquivRealProd_symm_apply,
      Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, fC, fK, rot,
      LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    have hinner : inner ℝ ({ re := s, im := u } : ℂ) ((ξ : ℂ) + (z : ℂ) * Complex.I) = s * ξ + u * z := by
      simp [Complex.inner]
      ring
    have hrot_eq : ({ re := s, im := u } : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) =
        ((s : ℂ) + (u : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) := by
      congr 1; apply Complex.ext <;> simp
    have hp := pRot_eq_complex θ s u
    rw [hrot_eq]
    have hprod_eq : ((((s : ℂ) + (u : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I)).re,
        (((s : ℂ) + (u : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I)).im) = pRot θ s u :=
      hp.symm
    rw [hprod_eq, hinner, ← mul_assoc, ← Complex.exp_add]
    by_cases hmem : pRot θ s u ∈ K
    · simp only [Set.indicator_of_mem hmem, Complex.ofReal_one, mul_one]
      congr 1; push_cast; ring
    · simp only [Set.indicator_of_notMem hmem, Complex.ofReal_zero, mul_zero]
  rw [hrew]
  have hint2d : Integrable (fun q : ℝ × ℝ =>
      Complex.exp (↑(-2 * π * q.1 * ξ) * Complex.I) *
        (Complex.exp (↑(-2 * π * q.2 * z) * Complex.I) * (fK K θ q.1 q.2 : ℂ))) := by
    have hmeas : Measurable (fun q : ℝ × ℝ =>
        Complex.exp (↑(-2 * π * q.1 * ξ) * Complex.I) *
          (Complex.exp (↑(-2 * π * q.2 * z) * Complex.I) * (fK K θ q.1 q.2 : ℂ))) := by
      have hf : Measurable (fun q : ℝ × ℝ => fK K θ q.1 q.2) :=
        (measurable_fK hK).comp (measurable_const.prodMk measurable_id)
      exact (by fun_prop : Measurable fun q : ℝ × ℝ => Complex.exp (↑(-2 * π * q.1 * ξ) * Complex.I)).mul
        ((by fun_prop : Measurable fun q : ℝ × ℝ => Complex.exp (↑(-2 * π * q.2 * z) * Complex.I)).mul
          (Complex.continuous_ofReal.measurable.comp hf))
    have hfin : volume (Icc (-M) M ×ˢ Icc (-M) M) ≠ ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact (ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top).ne
    refine Integrable.mono' (g := ((Icc (-M) M) ×ˢ (Icc (-M) M)).indicator (fun _ => (1 : ℝ))) ?_
      hmeas.aestronglyMeasurable ?_
    · exact (integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mpr
        (integrableOn_const (hs := hfin))
    · filter_upwards with ⟨s, u⟩
      rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
          one_mul, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fK_nonneg K θ s u)]
      by_cases hmem : (s, u) ∈ Icc (-M) M ×ˢ Icc (-M) M
      · simp only [Set.indicator_of_mem hmem]; exact fK_le_one K θ s u
      · rw [Set.indicator_of_notMem hmem]
        have hgt : M < |s| ∨ M < |u| := by
          simp only [mem_prod, mem_Icc, not_and_or, not_le] at hmem
          rcases hmem with (h | h) | (h | h)
          · exact Or.inl (by rw [lt_abs]; exact Or.inr (by linarith))
          · exact Or.inl (by rw [lt_abs]; exact Or.inl h)
          · exact Or.inr (by rw [lt_abs]; exact Or.inr (by linarith))
          · exact Or.inr (by rw [lt_abs]; exact Or.inl h)
        rw [fK_eq_zero_of_abs_gt hM0 hKM hgt]
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ (by rwa [← Measure.volume_eq_prod])]
  unfold WHat WK
  simp_rw [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
  congr 1; ext s
  rw [← integral_const_mul]

/-- Fourier Slice Theorem: wHat K θ ξ = 𝓕 (fC K) (ξ * exp(θ I)). -/
private lemma wHat_eq_fourier2D {K : Set (ℝ × ℝ)} (hK : IsCompact K) (θ ξ : ℝ) :
    wHat K θ ξ = 𝓕 (fC K) ((ξ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  have h := WHat_eq_fourier2D hK θ ξ 0
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at h
  rw [← h]
  unfold wHat WHat WK
  have hfun : (fun s : ℝ => (wK K θ s : ℂ)) = fun s => 𝓕 (fun u : ℝ => (fK K θ s u : ℂ)) 0 := by
    ext s
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
    unfold wK
    exact (integral_ofReal).symm
  rw [hfun]

private lemma integrable_fC {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    Integrable (fC K) volume := by
  have hmp := Complex.volume_preserving_equiv_real_prod
  have hcomp : fC K = (fun p : ℝ × ℝ => (K.indicator (fun _ => (1 : ℝ)) p : ℂ)) ∘ Complex.measurableEquivRealProd := rfl
  rw [hcomp, hmp.integrable_comp_emb Complex.measurableEquivRealProd.measurableEmbedding]
  have hind : Integrable (K.indicator (fun _ => (1 : ℂ))) :=
    (integrable_indicator_iff hK.isClosed.measurableSet).mpr
      (integrableOn_const (hs := hK.measure_lt_top.ne))
  refine hind.congr (Filter.Eventually.of_forall fun p => ?_)
  by_cases hp : p ∈ K <;> simp [hp]

private lemma continuous_fourier_fC {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    Continuous (𝓕 (fC K)) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
    (integrable_fC hK)

/-- 2D Plancherel norm of fC K equals volume.real K. -/
private lemma lintegral_norm_sq_fourier_fC {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    (∫⁻ v : ℂ, ENNReal.ofReal (‖𝓕 (fC K) v‖ ^ 2)) = ENNReal.ofReal (volume.real K) := by
  have hmp := Complex.volume_preserving_equiv_real_prod
  have hfC_int : Integrable (fC K) := integrable_fC hK
  have hfC_2 : MemLp (fC K) 2 volume := by
    refine MemLp.mono' (g := (Complex.measurableEquivRealProd ⁻¹' K).indicator (fun _ => (1 : ℝ))) ?_
      hfC_int.aestronglyMeasurable ?_
    · have hmeas : MeasurableSet (Complex.measurableEquivRealProd ⁻¹' K) :=
        Complex.measurableEquivRealProd.measurable hK.isClosed.measurableSet
      have hfin : volume (Complex.measurableEquivRealProd ⁻¹' K) ≠ ⊤ := by
        rw [hmp.measure_preimage hK.isClosed.measurableSet.nullMeasurableSet]
        exact hK.measure_lt_top.ne
      exact memLp_indicator_const 2 hmeas 1 (Or.inr hfin)
    · filter_upwards with x
      unfold fC
      by_cases hx : (x.re, x.im) ∈ K
      · have hx' : x ∈ Complex.measurableEquivRealProd ⁻¹' K := hx
        simp [hx, hx']
      · have hx' : x ∉ Complex.measurableEquivRealProd ⁻¹' K := hx
        simp [hx, hx']
  obtain ⟨_, hFf_int, hpl⟩ := plancherel_L1_L2 hfC_int hfC_2
  rw [← ofReal_integral_eq_lintegral_ofReal hFf_int (Filter.Eventually.of_forall fun _ => sq_nonneg _), hpl]
  congr 1
  have hnorm : (fun x : ℂ => ‖fC K x‖ ^ 2) =
      fun x : ℂ => K.indicator (fun _ => (1 : ℝ)) (Complex.measurableEquivRealProd x) := by
    ext x
    simp only [Complex.measurableEquivRealProd_apply, fC]
    by_cases hx : (x.re, x.im) ∈ K <;> simp [hx]
  rw [hnorm, hmp.integral_comp',
      integral_indicator_const _ hK.isClosed.measurableSet]
  simp

/-- Polar coordinates identity for wHat: ∫_0^π ∫_ℝ |ξ| ‖wHat K θ ξ‖^2 dξ dθ = volume.real K. -/
private lemma lintegral_wHat_energy {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    (∫⁻ θ in Ioc (0 : ℝ) π, ∫⁻ ξ : ℝ, ENNReal.ofReal (|ξ| * ‖wHat K θ ξ‖ ^ 2)) =
      ENNReal.ofReal (volume.real K) := by
  let G : ℂ → ℝ≥0∞ := fun v => ENNReal.ofReal (‖𝓕 (fC K) v‖ ^ 2)
  have hG_meas : Measurable G :=
    ENNReal.measurable_ofReal.comp ((continuous_fourier_fC hK).norm.pow 2).measurable
  have hrew : ∀ θ ξ, ENNReal.ofReal (|ξ| * ‖wHat K θ ξ‖ ^ 2) =
      ENNReal.ofReal |ξ| * G ((ξ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    intro θ ξ
    rw [wHat_eq_fourier2D hK θ ξ, ENNReal.ofReal_mul (abs_nonneg _)]
  simp_rw [hrew]
  -- Split ξ ∈ ℝ into Ioi 0 and Iio 0, and use Ioc 0 π =ᵐ Ioo 0 π
  have hIoc : (Ioc (0 : ℝ) π : Set ℝ) =ᵐ[volume] Ioo (0 : ℝ) π := Ioo_ae_eq_Ioc.symm
  rw [setLIntegral_congr hIoc]
  have hsplit_ξ : ∀ θ : ℝ,
      (∫⁻ ξ : ℝ, ENNReal.ofReal |ξ| * G ((ξ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * G ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) +
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * G ((r : ℂ) * Complex.exp (((θ - π : ℝ) : ℂ) * Complex.I))) := by
    intro θ
    have huniv : (univ : Set ℝ) =ᵐ[volume] (Ioi (0 : ℝ) ∪ Iio (0 : ℝ) : Set ℝ) := by
      have h : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ))ᶜ = {(0 : ℝ)} := by
        ext x
        simp only [mem_compl_iff, mem_union, mem_Ioi, mem_Iio, mem_singleton_iff, not_or, not_lt]
        exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun hx => ⟨hx.le, hx.ge⟩⟩
      rw [ae_eq_set]
      constructor
      · have : (univ : Set ℝ) \ (Ioi (0 : ℝ) ∪ Iio (0 : ℝ)) = {(0 : ℝ)} := by
          rw [← Set.compl_eq_univ_sdiff, h]
        rw [this]; simp
      · simp
    rw [← setLIntegral_univ, setLIntegral_congr huniv,
        lintegral_union (A := Ioi (0 : ℝ)) (B := Iio (0 : ℝ)) measurableSet_Iio
          (Set.disjoint_left.mpr fun x h1 h2 => lt_asymm (mem_Ioi.mp h1) (mem_Iio.mp h2))]
    congr 1
    · refine setLIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
      rw [abs_of_pos hr]
    · have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun ξ : ℝ => ENNReal.ofReal |ξ| * G ((ξ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) (Iio 0)
      have hpre : (Neg.neg ⁻¹' Iio (0 : ℝ)) = Ioi (0 : ℝ) := by ext r; simp
      rw [hpre] at hneg
      rw [← hneg]
      refine setLIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
      rw [abs_neg, abs_of_pos hr]
      congr 2
      rw [Complex.ofReal_neg, neg_mul, show ((θ - π : ℝ) : ℂ) * Complex.I = (θ : ℂ) * Complex.I - π * Complex.I by push_cast; ring,
          Complex.exp_sub, Complex.exp_pi_mul_I]
      ring
  simp_rw [hsplit_ξ]
  have hm_prod_G : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal p.2 * G ((p.2 : ℂ) * Complex.exp ((p.1 : ℂ) * Complex.I))) := by
    have hmap : Continuous (fun p : ℝ × ℝ => (p.2 : ℂ) * Complex.exp ((p.1 : ℂ) * Complex.I)) := by
      fun_prop
    exact (ENNReal.measurable_ofReal.comp measurable_snd).mul (hG_meas.comp hmap.measurable)
  rw [lintegral_add_left (Measurable.lintegral_prod_right' hm_prod_G)]
  -- Shift θ in the second term by -π so θ - π ∈ Ioo (-π) 0
  have hshift2 : (∫⁻ θ in Ioo (0 : ℝ) π,
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * G ((r : ℂ) * Complex.exp (((θ - π : ℝ) : ℂ) * Complex.I))) =
      ∫⁻ φ in Ioo (-π) (0 : ℝ),
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * G ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) := by
    have hmp := (measurePreserving_sub_right (volume : Measure ℝ) π).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.subRight π).measurableEmbedding
      (fun φ : ℝ => ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * G ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))
      (Ioo (-π) 0)
    have hpre : ((· - π) ⁻¹' Ioo (-π) (0 : ℝ)) = Ioo (0 : ℝ) π := by
      ext θ; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [hpre] at hmp
    exact hmp
  rw [hshift2, add_comm, ← lintegral_union measurableSet_Ioo
    (Set.disjoint_left.mpr fun x h1 h2 => not_lt_of_gt h1.2 h2.1)]
  have hunion : (Ioo (-π) (0 : ℝ) ∪ Ioo (0 : ℝ) π : Set ℝ) =ᵐ[volume] Ioo (-π) π := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null (fun x hx => ?_) (measure_singleton (0 : ℝ))
      simp only [Set.mem_sdiff, mem_union, mem_Ioo] at hx
      rcases hx with ⟨h1 | h2, hnot⟩
      · exact absurd ⟨h1.1, h1.2.trans Real.pi_pos⟩ hnot
      · exact absurd ⟨(neg_lt_zero.mpr Real.pi_pos).trans h2.1, h2.2⟩ hnot
    · refine measure_mono_null (fun x hx => ?_) (measure_singleton (0 : ℝ))
      simp only [Set.mem_sdiff, mem_union, mem_Ioo, not_or, not_and_or, not_lt] at hx
      rw [mem_singleton_iff]
      rcases hx with ⟨⟨h1, h2⟩, h3, h4⟩
      rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> linarith
  rw [setLIntegral_congr hunion]
  -- Swap (φ, r) to (r, φ) and apply Complex.lintegral_comp_polarCoord_symm!
  have hswap := MeasureTheory.lintegral_lintegral_swap
    (μ := volume.restrict (Ioo (-π) π)) (ν := volume.restrict (Ioi (0 : ℝ)))
    (f := fun φ r => ENNReal.ofReal r * G ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))
    hm_prod_G.aemeasurable
  have hm_prod_G2 : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal p.1 * G ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))) :=
    hm_prod_G.comp measurable_swap
  rw [hswap, ← MeasureTheory.lintegral_prod _ hm_prod_G2.aemeasurable,
      Measure.prod_restrict]
  have hpol := Complex.lintegral_comp_polarCoord_symm G
  have htarget : Complex.polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := Complex.polarCoord_target
  rw [← htarget]
  have hsymm : ∀ q : ℝ × ℝ, ENNReal.ofReal q.1 * G ((q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I)) =
      ENNReal.ofReal q.1 • G (Complex.polarCoord.symm q) := by
    intro ⟨r, φ⟩
    simp only [Complex.polarCoord_symm_apply, smul_eq_mul]
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  simp_rw [hsymm]
  rw [← Measure.volume_eq_prod]
  exact hpol.trans (lintegral_norm_sq_fourier_fC hK)

private lemma measurable_Qker (b : ℝ) : Measurable (fun p : ℝ × ℝ => Qker b p.1 p.2) := by
  have hc : Continuous (fun p : ℝ × ℝ => Qker b p.1 p.2) := by
    unfold Qker
    exact Continuous.div (continuous_fst.pow 2)
      (continuous_const.add ((continuous_const.mul (continuous_fst.pow 2)).mul (continuous_snd.pow 2)))
      (fun p => by positivity)
  exact hc.measurable

private lemma measurable_wK {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    Measurable (fun q : ℝ × ℝ => wK K q.1 q.2) := by
  unfold wK
  have hm : StronglyMeasurable (fun r : (ℝ × ℝ) × ℝ => fK K r.1.1 r.1.2 r.2) :=
    ((measurable_fK hK).comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).stronglyMeasurable
  exact (StronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ)) hm).measurable

private lemma measurable_WK {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    Measurable (fun q : ℝ × ℝ × ℝ => WK K q.1 q.2.1 q.2.2) := by
  unfold WK
  simp_rw [Real.fourier_real_eq_integral_exp_smul]
  have h1 : Continuous (fun r : (ℝ × ℝ × ℝ) × ℝ =>
      Complex.exp (↑(-2 * π * r.2 * r.1.2.2) * Complex.I)) := by fun_prop
  have h2 : Measurable (fun r : (ℝ × ℝ × ℝ) × ℝ => (fK K r.1.1 r.1.2.1 r.2 : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      ((measurable_fK hK).comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd)))
  exact (StronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
    (h1.measurable.smul h2).stronglyMeasurable).measurable

private lemma measurable_HHat {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    Measurable (fun q : ℝ × ℝ × ℝ => HHat K q.1 q.2.1 q.2.2) := by
  unfold HHat HK
  simp_rw [Real.fourier_real_eq_integral_exp_smul]
  have h1 : Continuous (fun r : (ℝ × ℝ × ℝ) × ℝ =>
      Complex.exp (↑(-2 * π * r.2 * r.1.2.1) * Complex.I)) := by fun_prop
  have hW2 : Measurable (fun r : (ℝ × ℝ × ℝ) × ℝ => ‖WK K r.1.1 r.2 r.1.2.2‖ ^ 2) :=
    ((measurable_WK hK).comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd.snd))).norm.pow_const 2
  have hw2 : Measurable (fun r : (ℝ × ℝ × ℝ) × ℝ => wK K r.1.1 r.2) :=
    (measurable_wK hK).comp (measurable_fst.fst.prodMk measurable_snd)
  exact (StronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
    (h1.measurable.smul (Complex.continuous_ofReal.measurable.comp ((hW2.div hw2).add hw2))).stronglyMeasurable).measurable

private lemma measurable_WHat {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    Measurable (fun q : ℝ × ℝ × ℝ => WHat K q.1 q.2.1 q.2.2) := by
  have heq : (fun q : ℝ × ℝ × ℝ => WHat K q.1 q.2.1 q.2.2) =
      fun q => 𝓕 (fC K) (((q.2.1 : ℂ) + (q.2.2 : ℂ) * Complex.I) * Complex.exp ((q.1 : ℂ) * Complex.I)) := by
    ext ⟨θ, ξ, z⟩; exact WHat_eq_fourier2D hK θ ξ z
  rw [heq]
  have hc : Continuous (fun q : ℝ × ℝ × ℝ =>
      ((q.2.1 : ℂ) + (q.2.2 : ℂ) * Complex.I) * Complex.exp ((q.1 : ℂ) * Complex.I)) := by fun_prop
  exact ((continuous_fourier_fC hK).comp hc).measurable

private lemma measurable_wHat {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    Measurable (fun q : ℝ × ℝ => wHat K q.1 q.2) := by
  have heq : (fun q : ℝ × ℝ => wHat K q.1 q.2) =
      fun q => 𝓕 (fC K) ((q.2 : ℂ) * Complex.exp ((q.1 : ℂ) * Complex.I)) := by
    ext ⟨θ, ξ⟩; exact wHat_eq_fourier2D hK θ ξ
  rw [heq]
  have hc : Continuous (fun q : ℝ × ℝ => (q.2 : ℂ) * Complex.exp ((q.1 : ℂ) * Complex.I)) := by fun_prop
  exact ((continuous_fourier_fC hK).comp hc).measurable

/-- Express the Qker-weighted L2 Fourier norm via the τ-integrated shift-difference norm. -/
private lemma lintegral_Qker_fourier_eq_shift {b z : ℝ} (hb : 0 < b) (hz : z ≠ 0)
    {u : ℝ → ℂ} (hum : Measurable u) (hu1 : Integrable u) (hu2 : MemLp u 2 volume) :
    (∫⁻ ξ : ℝ, ENNReal.ofReal (Qker b ξ z * ‖𝓕 u ξ‖ ^ 2)) =
      ENNReal.ofReal ((b * z) ^ 2)⁻¹ * ENNReal.ofReal (1 / 2) *
        ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-τ)) *
          ∫⁻ s : ℝ, ENNReal.ofReal (‖u (s + b * z * τ / (2 * π)) - u s‖ ^ 2) := by
  have hFu_cont : Continuous (𝓕 u) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hu1
  have hm_expcos : ∀ ξ : ℝ, Measurable (fun τ : ℝ =>
      ENNReal.ofReal (Real.exp (-τ) * (1 - Real.cos (b * z * ξ * τ)))) := fun ξ =>
    ENNReal.measurable_ofReal.comp (by fun_prop : Continuous fun τ : ℝ =>
      Real.exp (-τ) * (1 - Real.cos (b * z * ξ * τ))).measurable
  have hm_pair : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (Real.exp (-p.2)) *
        ENNReal.ofReal ((1 - Real.cos (b * z * p.1 * p.2)) * ‖𝓕 u p.1‖ ^ 2)) := by
    have hc1 : Continuous (fun p : ℝ × ℝ => Real.exp (-p.2)) := by fun_prop
    have hc2 : Continuous (fun p : ℝ × ℝ => (1 - Real.cos (b * z * p.1 * p.2)) * ‖𝓕 u p.1‖ ^ 2) :=
      (continuous_const.sub (Real.continuous_cos.comp (by fun_prop))).mul
        ((hFu_cont.comp continuous_fst).norm.pow 2)
    exact (ENNReal.measurable_ofReal.comp hc1.measurable).mul
      (ENNReal.measurable_ofReal.comp hc2.measurable)
  have hrew1 : ∀ ξ : ℝ, ENNReal.ofReal (Qker b ξ z * ‖𝓕 u ξ‖ ^ 2) =
      ENNReal.ofReal ((b * z) ^ 2)⁻¹ *
        ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-τ)) *
          ENNReal.ofReal ((1 - Real.cos (b * z * ξ * τ)) * ‖𝓕 u ξ‖ ^ 2) := by
    intro ξ
    rw [ENNReal.ofReal_mul (Qker_nonneg b ξ z), Qker_eq_lintegral_exp_cos hb hz, mul_assoc,
        ← lintegral_mul_const _ (hm_expcos ξ)]
    congr 1; congr 1; ext τ
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by
      exact mul_nonneg (Real.exp_pos _).le (by linarith [Real.cos_le_one (b * z * ξ * τ)]))]
    congr 1; ring
  simp_rw [hrew1]
  rw [lintegral_const_mul _ (Measurable.lintegral_prod_right' hm_pair)]
  have hswap := MeasureTheory.lintegral_lintegral_swap
    (μ := (volume : Measure ℝ)) (ν := volume.restrict (Ioi (0 : ℝ)))
    (f := fun ξ τ => ENNReal.ofReal (Real.exp (-τ)) *
      ENNReal.ofReal ((1 - Real.cos (b * z * ξ * τ)) * ‖𝓕 u ξ‖ ^ 2))
    hm_pair.aemeasurable
  rw [hswap]
  have hinner : ∀ τ : ℝ,
      (∫⁻ ξ : ℝ, ENNReal.ofReal (Real.exp (-τ)) *
        ENNReal.ofReal ((1 - Real.cos (b * z * ξ * τ)) * ‖𝓕 u ξ‖ ^ 2)) =
        ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (Real.exp (-τ)) *
          ∫⁻ s : ℝ, ENNReal.ofReal (‖u (s + b * z * τ / (2 * π)) - u s‖ ^ 2)) := by
    intro τ
    have hm_ξ : Measurable (fun ξ : ℝ => ENNReal.ofReal ((1 - Real.cos (b * z * ξ * τ)) * ‖𝓕 u ξ‖ ^ 2)) := by
      have hc : Continuous (fun ξ : ℝ => (1 - Real.cos (b * z * ξ * τ)) * ‖𝓕 u ξ‖ ^ 2) :=
        (continuous_const.sub (Real.continuous_cos.comp (by fun_prop))).mul (hFu_cont.norm.pow 2)
      exact ENNReal.measurable_ofReal.comp hc.measurable
    rw [lintegral_const_mul _ hm_ξ]
    have harg : ∀ ξ, b * z * ξ * τ = 2 * π * ξ * (b * z * τ / (2 * π)) := by
      intro ξ; field_simp [Real.pi_ne_zero]
    simp_rw [harg]
    rw [shift_diff_plancherel hu1 hu2 (b * z * τ / (2 * π))]
    ring
  simp_rw [hinner]
  have hm_diff : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (‖u (p.2 + b * z * p.1 / (2 * π)) - u p.2‖ ^ 2)) := by
    have harg : Continuous (fun p : ℝ × ℝ => p.2 + b * z * p.1 / (2 * π)) := by fun_prop
    exact ENNReal.measurable_ofReal.comp
      (((hum.comp harg.measurable).sub (hum.comp measurable_snd)).norm.pow_const 2)
  have hm_tau : Measurable (fun τ : ℝ => ENNReal.ofReal (Real.exp (-τ)) *
      ∫⁻ s : ℝ, ENNReal.ofReal (‖u (s + b * z * τ / (2 * π)) - u s‖ ^ 2)) :=
    (ENNReal.measurable_ofReal.comp (by fun_prop : Continuous fun τ : ℝ => Real.exp (-τ)).measurable).mul
      (Measurable.lintegral_prod_right' hm_diff)
  rw [lintegral_const_mul _ hm_tau, mul_assoc]

private lemma lintegral_four_mul_add {c0 : ℝ≥0∞} {F G : ℝ → ℝ → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    4 * (c0 * ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-τ)) * ∫⁻ s : ℝ, F τ s) +
      c0 * ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-τ)) * ∫⁻ s : ℝ, G τ s =
    c0 * ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-τ)) * ∫⁻ s : ℝ, (4 * F τ s + G τ s) := by
  rw [mul_left_comm (4 : ℝ≥0∞) c0, ← mul_add]
  congr 1
  rw [← lintegral_const_mul' (4 : ℝ≥0∞) _ ENNReal.ofNat_ne_top]
  have h4 : ∀ τ : ℝ,
      4 * (ENNReal.ofReal (Real.exp (-τ)) * ∫⁻ s : ℝ, F τ s) =
        ENNReal.ofReal (Real.exp (-τ)) * ∫⁻ s : ℝ, 4 * F τ s := by
    intro τ
    rw [mul_left_comm (4 : ℝ≥0∞), ← lintegral_const_mul' (4 : ℝ≥0∞) _ ENNReal.ofNat_ne_top]
  simp_rw [h4]
  have hm4F : Measurable (fun p : ℝ × ℝ => 4 * F p.1 p.2) :=
    measurable_const.mul hF
  have hm_tau : Measurable (fun τ : ℝ => ENNReal.ofReal (Real.exp (-τ)) * ∫⁻ s : ℝ, 4 * F τ s) :=
    (ENNReal.measurable_ofReal.comp (by fun_prop : Continuous fun τ : ℝ => Real.exp (-τ)).measurable).mul
      hm4F.lintegral_prod_right'
  rw [← lintegral_add_left hm_tau]
  congr 1; ext τ
  have hm4F_s : Measurable (fun s : ℝ => 4 * F τ s) :=
    hm4F.comp (measurable_const.prodMk measurable_id)
  rw [← mul_add, ← lintegral_add_left hm4F_s]

private lemma measurable_slice_2 {α : Type*} [MeasurableSpace α] {F : ℝ → ℝ → ℝ → α}
    (hF : Measurable (fun q : ℝ × ℝ × ℝ => F q.1 q.2.1 q.2.2)) (a c : ℝ) :
    Measurable (fun b : ℝ => F a b c) :=
  hF.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))

private lemma measurable_slice_3 {α : Type*} [MeasurableSpace α] {F : ℝ → ℝ → ℝ → α}
    (hF : Measurable (fun q : ℝ × ℝ × ℝ => F q.1 q.2.1 q.2.2)) (a b : ℝ) :
    Measurable (fun c : ℝ => F a b c) :=
  hF.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

private lemma measurable_reassoc {α : Type*} [MeasurableSpace α] {F : ℝ → ℝ → ℝ → α}
    (hF : Measurable (fun q : ℝ × ℝ × ℝ => F q.1 q.2.1 q.2.2)) :
    Measurable (fun r : (ℝ × ℝ) × ℝ => F r.1.1 r.1.2 r.2) :=
  hF.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))

private lemma integrable_wK_s {K : Set (ℝ × ℝ)} (hK : IsCompact K) (θ : ℝ) :
    Measurable (fun s => (wK K θ s : ℂ)) ∧ Integrable (fun s => (wK K θ s : ℂ)) ∧
      MemLp (fun s => (wK K θ s : ℂ)) 2 volume := by
  obtain ⟨M, hM, hKM⟩ := exists_radius_of_isCompact hK
  have hM0 : 0 ≤ M := by linarith
  have hw_m : Measurable (fun s => wK K θ s) :=
    (measurable_wK hK).comp (measurable_const.prodMk measurable_id)
  have hw_meas : Measurable (fun s => (wK K θ s : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp hw_m
  obtain ⟨hw1, hw2⟩ := integrable_of_bounded_support hw_meas.aestronglyMeasurable hM0
    (fun s hs => by simp [(wK_bounds hK hM0 hKM θ s).2.2 hs])
    (fun s => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wK_bounds hK hM0 hKM θ s).1]
      exact (wK_bounds hK hM0 hKM θ s).2.1)
  exact ⟨hw_meas, hw1, hw2⟩

private lemma integrable_WK_s {K : Set (ℝ × ℝ)} (hK : IsCompact K) (θ z : ℝ) :
    Measurable (fun s => WK K θ s z) ∧ Integrable (fun s => WK K θ s z) ∧
      MemLp (fun s => WK K θ s z) 2 volume := by
  obtain ⟨M, hM, hKM⟩ := exists_radius_of_isCompact hK
  have hM0 : 0 ≤ M := by linarith
  have hW_meas : Measurable (fun s => WK K θ s z) :=
    measurable_slice_2 (measurable_WK hK) θ z
  obtain ⟨hW1, hW2⟩ := integrable_of_bounded_support hW_meas.aestronglyMeasurable hM0
    (fun s hs => by
      have h0 := (wK_bounds hK hM0 hKM θ s).2.2 hs
      have hle := WK_norm_le_wK K θ s z
      rw [h0] at hle
      exact norm_le_zero_iff.mp hle)
    (fun s => (WK_norm_le_wK K θ s z).trans (wK_bounds hK hM0 hKM θ s).2.1)
  exact ⟨hW_meas, hW1, hW2⟩

private lemma integrable_HK_s {K : Set (ℝ × ℝ)} (hK : IsCompact K) (θ z : ℝ) :
    Measurable (fun s => (HK K θ s z : ℂ)) ∧ Integrable (fun s => (HK K θ s z : ℂ)) ∧
      MemLp (fun s => (HK K θ s z : ℂ)) 2 volume := by
  obtain ⟨M, hM, hKM⟩ := exists_radius_of_isCompact hK
  have hM0 : 0 ≤ M := by linarith
  have hw_m : Measurable (fun s => wK K θ s) :=
    (measurable_wK hK).comp (measurable_const.prodMk measurable_id)
  have hW_meas : Measurable (fun s => WK K θ s z) :=
    measurable_slice_2 (measurable_WK hK) θ z
  have hH_meas : Measurable (fun s => (HK K θ s z : ℂ)) := by
    unfold HK
    exact Complex.continuous_ofReal.measurable.comp (((hW_meas.norm.pow_const 2).div hw_m).add hw_m)
  obtain ⟨hH1, hH2⟩ := integrable_of_bounded_support hH_meas.aestronglyMeasurable hM0
    (fun s hs => by simp [(HK_bounds hK hM0 hKM θ s z).2.2 hs])
    (fun s => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (HK_bounds hK hM0 hKM θ s z).1]
      exact (HK_bounds hK hM0 hKM θ s z).2.1)
  exact ⟨hH_meas, hH1, hH2⟩

/-- Pointwise weighted Plancherel inequality in ξ for fixed θ and z ≠ 0. -/
private lemma weighted_plancherel_slice {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    {b : ℝ} (hb : 0 < b) (θ z : ℝ) (hz : z ≠ 0) :
    (∫⁻ ξ : ℝ, ENNReal.ofReal (Qker b ξ z * ‖HHat K θ ξ z‖ ^ 2)) ≤
      4 * (∫⁻ ξ : ℝ, ENNReal.ofReal (Qker b ξ z * ‖WHat K θ ξ z‖ ^ 2)) +
        ∫⁻ ξ : ℝ, ENNReal.ofReal (Qker b ξ z * ‖wHat K θ ξ‖ ^ 2) := by
  obtain ⟨hH_meas, hH1, hH2⟩ := integrable_HK_s hK θ z
  obtain ⟨hW_meas, hW1, hW2⟩ := integrable_WK_s hK θ z
  obtain ⟨hw_meas, hw1, hw2⟩ := integrable_wK_s hK θ
  have hH_eq : (∫⁻ ξ : ℝ, ENNReal.ofReal (Qker b ξ z * ‖HHat K θ ξ z‖ ^ 2)) =
      ENNReal.ofReal ((b * z) ^ 2)⁻¹ * ENNReal.ofReal (1 / 2) *
        ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-τ)) *
          ∫⁻ s : ℝ, ENNReal.ofReal (‖(HK K θ (s + b * z * τ / (2 * π)) z : ℂ) - (HK K θ s z : ℂ)‖ ^ 2) :=
    lintegral_Qker_fourier_eq_shift hb hz hH_meas hH1 hH2
  have hW_eq : (∫⁻ ξ : ℝ, ENNReal.ofReal (Qker b ξ z * ‖WHat K θ ξ z‖ ^ 2)) =
      ENNReal.ofReal ((b * z) ^ 2)⁻¹ * ENNReal.ofReal (1 / 2) *
        ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-τ)) *
          ∫⁻ s : ℝ, ENNReal.ofReal (‖WK K θ (s + b * z * τ / (2 * π)) z - WK K θ s z‖ ^ 2) :=
    lintegral_Qker_fourier_eq_shift hb hz hW_meas hW1 hW2
  have hw_eq : (∫⁻ ξ : ℝ, ENNReal.ofReal (Qker b ξ z * ‖wHat K θ ξ‖ ^ 2)) =
      ENNReal.ofReal ((b * z) ^ 2)⁻¹ * ENNReal.ofReal (1 / 2) *
        ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-τ)) *
          ∫⁻ s : ℝ, ENNReal.ofReal (‖(wK K θ (s + b * z * τ / (2 * π)) : ℂ) - (wK K θ s : ℂ)‖ ^ 2) :=
    lintegral_Qker_fourier_eq_shift hb hz hw_meas hw1 hw2
  rw [hH_eq, hW_eq, hw_eq]
  have hm_Wdiff : Measurable (Function.uncurry fun τ s : ℝ =>
      ENNReal.ofReal (‖WK K θ (s + b * z * τ / (2 * π)) z - WK K θ s z‖ ^ 2)) := by
    have harg : Continuous (fun p : ℝ × ℝ => p.2 + b * z * p.1 / (2 * π)) := by fun_prop
    exact ENNReal.measurable_ofReal.comp
      (((hW_meas.comp harg.measurable).sub (hW_meas.comp measurable_snd)).norm.pow_const 2)
  rw [lintegral_four_mul_add
      (c0 := ENNReal.ofReal ((b * z) ^ 2)⁻¹ * ENNReal.ofReal (1 / 2))
      (F := fun τ s => ENNReal.ofReal (‖WK K θ (s + b * z * τ / (2 * π)) z - WK K θ s z‖ ^ 2))
      (G := fun τ s => ENNReal.ofReal (‖(wK K θ (s + b * z * τ / (2 * π)) : ℂ) - (wK K θ s : ℂ)‖ ^ 2))
      hm_Wdiff]
  refine mul_le_mul' le_rfl (lintegral_mono fun τ => mul_le_mul' le_rfl (lintegral_mono fun s => ?_))
  have hpoint : (HK K θ (s + b * z * τ / (2 * π)) z - HK K θ s z) ^ 2 ≤
      4 * ‖WK K θ (s + b * z * τ / (2 * π)) z - WK K θ s z‖ ^ 2 +
        (wK K θ (s + b * z * τ / (2 * π)) - wK K θ s) ^ 2 := by
    unfold HK
    exact delta_H_sq_le (WK_norm_le_wK K θ (s + b * z * τ / (2 * π)) z)
      (WK_norm_le_wK K θ s z)
  have hnorm_H : ‖(HK K θ (s + b * z * τ / (2 * π)) z : ℂ) - (HK K θ s z : ℂ)‖ ^ 2 =
      (HK K θ (s + b * z * τ / (2 * π)) z - HK K θ s z) ^ 2 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hnorm_w : ‖(wK K θ (s + b * z * τ / (2 * π)) : ℂ) - (wK K θ s : ℂ)‖ ^ 2 =
      (wK K θ (s + b * z * τ / (2 * π)) - wK K θ s) ^ 2 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hnorm_H, hnorm_w, ← ENNReal.ofReal_ofNat 4,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
      ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hpoint

/-- Full weighted Plancherel bound: ∫_0^π ∫_ξ ∫_z Q(ξ, z) ‖Ĥ(θ, ξ, z)‖^2 ≤ 5 π |K| / b. -/
private lemma weighted_plancherel_H {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    {b : ℝ} (hb : 0 < b) :
    (∫⁻ θ in Ioc (0 : ℝ) π, ∫⁻ ξ : ℝ, ∫⁻ z : ℝ,
      ENNReal.ofReal (Qker b ξ z * ‖HHat K θ ξ z‖ ^ 2)) ≤
      ENNReal.ofReal (5 * π * volume.real K / b) := by
  have hHHat_meas := measurable_HHat hK
  have hWHat_meas := measurable_WHat hK
  have hwHat_meas := measurable_wHat hK
  have hFfC_cont := continuous_fourier_fC hK
  have hQ_meas := measurable_Qker b
  -- Swap ξ and z for each θ, apply weighted_plancherel_slice a.e. in z (z ≠ 0)
  have hslice_int : ∀ θ : ℝ,
      (∫⁻ ξ : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal (Qker b ξ z * ‖HHat K θ ξ z‖ ^ 2)) ≤
        4 * (∫⁻ ξ : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal (Qker b ξ z * ‖WHat K θ ξ z‖ ^ 2)) +
          ∫⁻ ξ : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal (Qker b ξ z * ‖wHat K θ ξ‖ ^ 2) := by
    intro θ
    have hmH : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (Qker b p.1 p.2 * ‖HHat K θ p.1 p.2‖ ^ 2)) :=
      ENNReal.measurable_ofReal.comp (hQ_meas.mul
        ((hHHat_meas.comp (measurable_const.prodMk measurable_id)).norm.pow_const 2))
    have hmW : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (Qker b p.1 p.2 * ‖WHat K θ p.1 p.2‖ ^ 2)) :=
      ENNReal.measurable_ofReal.comp (hQ_meas.mul
        ((hWHat_meas.comp (measurable_const.prodMk measurable_id)).norm.pow_const 2))
    have hmw : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (Qker b p.1 p.2 * ‖wHat K θ p.1‖ ^ 2)) :=
      ENNReal.measurable_ofReal.comp (hQ_meas.mul
        ((hwHat_meas.comp (measurable_const.prodMk measurable_fst)).norm.pow_const 2))
    have hswapH := MeasureTheory.lintegral_lintegral_swap
      (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (f := fun ξ z => ENNReal.ofReal (Qker b ξ z * ‖HHat K θ ξ z‖ ^ 2)) hmH.aemeasurable
    have hswapW := MeasureTheory.lintegral_lintegral_swap
      (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (f := fun ξ z => ENNReal.ofReal (Qker b ξ z * ‖WHat K θ ξ z‖ ^ 2)) hmW.aemeasurable
    have hswapw := MeasureTheory.lintegral_lintegral_swap
      (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (f := fun ξ z => ENNReal.ofReal (Qker b ξ z * ‖wHat K θ ξ‖ ^ 2)) hmw.aemeasurable
    have hmW_z : Measurable (fun z : ℝ => ∫⁻ ξ : ℝ, ENNReal.ofReal (Qker b ξ z * ‖WHat K θ ξ z‖ ^ 2)) :=
      (hmW.comp measurable_swap).lintegral_prod_right'
    have hm4W_z : Measurable (fun z : ℝ => 4 * ∫⁻ ξ : ℝ, ENNReal.ofReal (Qker b ξ z * ‖WHat K θ ξ z‖ ^ 2)) :=
      measurable_const.mul hmW_z
    rw [hswapH, hswapW, hswapw, ← lintegral_const_mul _ hmW_z, ← lintegral_add_left hm4W_z]
    refine lintegral_mono_ae ?_
    have hne0 : ∀ᵐ z : ℝ ∂volume, z ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne0] with z hz
    exact weighted_plancherel_slice hK hb θ z hz
  -- Integrate hslice_int over θ ∈ Ioc 0 π
  have hstep_θ :
      (∫⁻ θ in Ioc (0 : ℝ) π, ∫⁻ ξ : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal (Qker b ξ z * ‖HHat K θ ξ z‖ ^ 2)) ≤
        4 * (∫⁻ θ in Ioc (0 : ℝ) π, ∫⁻ ξ : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal (Qker b ξ z * ‖WHat K θ ξ z‖ ^ 2)) +
          ∫⁻ θ in Ioc (0 : ℝ) π, ∫⁻ ξ : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal (Qker b ξ z * ‖wHat K θ ξ‖ ^ 2) := by
    calc _ ≤ ∫⁻ θ in Ioc (0 : ℝ) π,
              (4 * (∫⁻ ξ : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal (Qker b ξ z * ‖WHat K θ ξ z‖ ^ 2)) +
                ∫⁻ ξ : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal (Qker b ξ z * ‖wHat K θ ξ‖ ^ 2)) :=
            lintegral_mono (fun θ => hslice_int θ)
      _ = _ := by
            have hmW3 : Measurable (fun r : (ℝ × ℝ) × ℝ =>
                ENNReal.ofReal (Qker b r.1.2 r.2 * ‖WHat K r.1.1 r.1.2 r.2‖ ^ 2)) :=
              ENNReal.measurable_ofReal.comp
                ((hQ_meas.comp (measurable_fst.snd.prodMk measurable_snd)).mul
                  ((hWHat_meas.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).norm.pow_const 2))
            have hmW : Measurable (fun θ : ℝ => ∫⁻ ξ : ℝ, ∫⁻ z : ℝ,
                ENNReal.ofReal (Qker b ξ z * ‖WHat K θ ξ z‖ ^ 2)) :=
              hmW3.lintegral_prod_right'.lintegral_prod_right'
            have hm4W : Measurable (fun θ : ℝ => 4 * ∫⁻ ξ : ℝ, ∫⁻ z : ℝ,
                ENNReal.ofReal (Qker b ξ z * ‖WHat K θ ξ z‖ ^ 2)) :=
              measurable_const.mul hmW
            rw [lintegral_add_left hm4W, lintegral_const_mul _ hmW]
  -- Evaluate the wHat term: = ofReal (π * volume.real K / b)
  have hw_term :
      (∫⁻ θ in Ioc (0 : ℝ) π, ∫⁻ ξ : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal (Qker b ξ z * ‖wHat K θ ξ‖ ^ 2)) =
        ENNReal.ofReal (π * volume.real K / b) := by
    have hinner : ∀ θ ξ : ℝ,
        (∫⁻ z : ℝ, ENNReal.ofReal (Qker b ξ z * ‖wHat K θ ξ‖ ^ 2)) =
          ENNReal.ofReal (π / b) * ENNReal.ofReal (|ξ| * ‖wHat K θ ξ‖ ^ 2) := by
      intro θ ξ
      have h1 : ∀ z, ENNReal.ofReal (Qker b ξ z * ‖wHat K θ ξ‖ ^ 2) =
          ENNReal.ofReal (Qker b ξ z) * ENNReal.ofReal (‖wHat K θ ξ‖ ^ 2) := fun z =>
        ENNReal.ofReal_mul (Qker_nonneg b ξ z)
      simp_rw [h1]
      have hmQz : Measurable (fun z : ℝ => ENNReal.ofReal (Qker b ξ z)) :=
        ENNReal.measurable_ofReal.comp (hQ_meas.comp (measurable_const.prodMk measurable_id))
      rw [lintegral_mul_const _ hmQz, lintegral_Qker_z hb,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    simp_rw [hinner]
    have hpull : ∀ θ, (∫⁻ ξ : ℝ, ENNReal.ofReal (π / b) * ENNReal.ofReal (|ξ| * ‖wHat K θ ξ‖ ^ 2)) =
        ENNReal.ofReal (π / b) * ∫⁻ ξ : ℝ, ENNReal.ofReal (|ξ| * ‖wHat K θ ξ‖ ^ 2) := fun θ =>
      lintegral_const_mul' (ENNReal.ofReal (π / b)) _ ENNReal.ofReal_ne_top
    simp_rw [hpull]
    rw [lintegral_const_mul' (ENNReal.ofReal (π / b)) _ ENNReal.ofReal_ne_top,
        lintegral_wHat_energy hK, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  -- Bound the WHat term: ≤ ofReal (π * volume.real K / b)
  have hW_term :
      (∫⁻ θ in Ioc (0 : ℝ) π, ∫⁻ ξ : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal (Qker b ξ z * ‖WHat K θ ξ z‖ ^ 2)) ≤
        ENNReal.ofReal (π * volume.real K / b) := by
    have hrot_inner : ∀ θ : ℝ,
        (∫⁻ ξ : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal (Qker b ξ z * ‖WHat K θ ξ z‖ ^ 2)) =
          ∫⁻ v : ℂ, ENNReal.ofReal (Qker b (v * Complex.exp (-(θ : ℂ) * Complex.I)).re
            (v * Complex.exp (-(θ : ℂ) * Complex.I)).im) * ENNReal.ofReal (‖𝓕 (fC K) v‖ ^ 2) := by
      intro θ
      have hmeas_2d : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (Qker b p.1 p.2 * ‖WHat K θ p.1 p.2‖ ^ 2)) :=
        ENNReal.measurable_ofReal.comp (hQ_meas.mul
          ((hWHat_meas.comp (measurable_const.prodMk measurable_id)).norm.pow_const 2))
      rw [← MeasureTheory.lintegral_prod _ hmeas_2d.aemeasurable]
      let rot : ℂ ≃ₗᵢ[ℝ] ℂ :=
        { toLinearEquiv :=
            { toFun := fun x => x * Complex.exp ((θ : ℂ) * Complex.I)
              invFun := fun x => x * Complex.exp (-(θ : ℂ) * Complex.I)
              map_add' := fun x y => add_mul _ _ _
              map_smul' := fun r x => by simp [Complex.real_smul, mul_assoc]
              left_inv := fun x => by dsimp only; rw [mul_assoc, ← Complex.exp_add]; simp
              right_inv := fun x => by dsimp only; rw [mul_assoc, ← Complex.exp_add]; simp }
          norm_map' := fun x => by simp [Complex.norm_exp_ofReal_mul_I] }
      let e : ℝ × ℝ ≃ᵐ ℂ := Complex.measurableEquivRealProd.symm.trans rot.toHomeomorph.toMeasurableEquiv
      have hmp_rot : MeasurePreserving rot volume volume := rot.measurePreserving
      have hmp_e : MeasurePreserving e volume volume :=
        hmp_rot.comp Complex.volume_preserving_equiv_real_prod.symm
      rw [← hmp_e.lintegral_comp_emb e.measurableEmbedding
        (fun v : ℂ => ENNReal.ofReal (Qker b (v * Complex.exp (-(θ : ℂ) * Complex.I)).re
          (v * Complex.exp (-(θ : ℂ) * Complex.I)).im) * ENNReal.ofReal (‖𝓕 (fC K) v‖ ^ 2))]
      congr 1; ext ⟨ξ, z⟩
      have he_val : e (ξ, z) = ((ξ : ℂ) + (z : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) := by
        change (Complex.measurableEquivRealProd.symm (ξ, z)) * Complex.exp ((θ : ℂ) * Complex.I) = _
        simp only [Complex.measurableEquivRealProd_symm_apply]
        congr 1; apply Complex.ext <;> simp
      have hback : e (ξ, z) * Complex.exp (-(θ : ℂ) * Complex.I) = (ξ : ℂ) + (z : ℂ) * Complex.I := by
        rw [he_val, mul_assoc, ← Complex.exp_add]; simp
      rw [hback, he_val, ← WHat_eq_fourier2D hK θ ξ z, ENNReal.ofReal_mul (Qker_nonneg b ξ z)]
      simp
    simp_rw [hrot_inner]
    have hswap := MeasureTheory.lintegral_lintegral_swap
      (μ := volume.restrict (Ioc (0 : ℝ) π)) (ν := (volume : Measure ℂ))
      (f := fun θ v => ENNReal.ofReal (Qker b (v * Complex.exp (-(θ : ℂ) * Complex.I)).re
        (v * Complex.exp (-(θ : ℂ) * Complex.I)).im) * ENNReal.ofReal (‖𝓕 (fC K) v‖ ^ 2))
      (by
        have hrot_c : Continuous (fun p : ℝ × ℂ => p.2 * Complex.exp (-(p.1 : ℂ) * Complex.I)) := by
          fun_prop
        have hQ_c : Continuous (fun p : ℝ × ℂ =>
            Qker b (p.2 * Complex.exp (-(p.1 : ℂ) * Complex.I)).re
              (p.2 * Complex.exp (-(p.1 : ℂ) * Complex.I)).im) := by
          unfold Qker
          exact Continuous.div ((Complex.continuous_re.comp hrot_c).pow 2)
            (continuous_const.add (((continuous_const.mul ((Complex.continuous_re.comp hrot_c).pow 2)).mul
              ((Complex.continuous_im.comp hrot_c).pow 2))))
            (fun p => by positivity)
        have hF_c : Continuous (fun p : ℝ × ℂ => ‖𝓕 (fC K) p.2‖ ^ 2) :=
          (hFfC_cont.comp continuous_snd).norm.pow 2
        exact ((ENNReal.measurable_ofReal.comp hQ_c.measurable).mul
          (ENNReal.measurable_ofReal.comp hF_c.measurable)).aemeasurable)
    rw [hswap]
    have hinner_le : ∀ v : ℂ,
        (∫⁻ θ in Ioc (0 : ℝ) π, ENNReal.ofReal (Qker b (v * Complex.exp (-(θ : ℂ) * Complex.I)).re
          (v * Complex.exp (-(θ : ℂ) * Complex.I)).im) * ENNReal.ofReal (‖𝓕 (fC K) v‖ ^ 2)) ≤
          ENNReal.ofReal (π / b) * ENNReal.ofReal (‖𝓕 (fC K) v‖ ^ 2) := by
      intro v
      have hcont : Continuous (fun θ : ℝ => Qker b (v * Complex.exp (-(θ : ℂ) * Complex.I)).re
          (v * Complex.exp (-(θ : ℂ) * Complex.I)).im) := by
        unfold Qker
        exact Continuous.div (by fun_prop) (by fun_prop) (fun θ => by positivity)
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      refine mul_le_mul' ?_ le_rfl
      have hint : IntegrableOn (fun θ : ℝ => Qker b (v * Complex.exp (-(θ : ℂ) * Complex.I)).re
          (v * Complex.exp (-(θ : ℂ) * Complex.I)).im) (Ioc 0 π) :=
        hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => Qker_nonneg _ _ _)]
      exact ENNReal.ofReal_le_ofReal (angular_Qker_le hb v)
    calc _ ≤ ∫⁻ v : ℂ, ENNReal.ofReal (π / b) * ENNReal.ofReal (‖𝓕 (fC K) v‖ ^ 2) :=
          lintegral_mono hinner_le
      _ = ENNReal.ofReal (π / b) * ∫⁻ v : ℂ, ENNReal.ofReal (‖𝓕 (fC K) v‖ ^ 2) :=
          lintegral_const_mul' (ENNReal.ofReal (π / b)) _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (π / b) * ENNReal.ofReal (volume.real K) := by
          rw [lintegral_norm_sq_fourier_fC hK]
      _ = ENNReal.ofReal (π * volume.real K / b) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  calc _ ≤ 4 * ENNReal.ofReal (π * volume.real K / b) + ENNReal.ofReal (π * volume.real K / b) :=
        hstep_θ.trans (add_le_add (mul_le_mul' le_rfl hW_term) hw_term.le)
    _ = ENNReal.ofReal (5 * π * volume.real K / b) := by
        rw [← ENNReal.ofReal_ofNat 4,
            ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-! ### Section 5: Compactly Supported C1 Case -/

private def innerCos (K : Set (ℝ × ℝ)) (θ ξ d : ℝ) : ℝ :=
  ∫ s : ℝ, aK K θ s d * (∫ t : ℝ, wK K θ t * Real.cos (2 * π * ξ * (t - s)))

private def Jinner (K : Set (ℝ × ℝ)) (φ : ℝ → ℝ) (θ ξ : ℝ) : ℝ :=
  ∫ d : ℝ, (4 * π * |ξ| * φ (d / (4 * π * |ξ|))) * innerCos K θ ξ d

private def Jval (K : Set (ℝ × ℝ)) (φ : ℝ → ℝ) : ℝ :=
  ∫ θ in Ioc (0 : ℝ) π, ∫ ξ : ℝ, Jinner K φ θ ξ

private lemma gK_bounds {K : Set (ℝ × ℝ)} (hK : IsCompact K) {M : ℝ} (hM : 0 ≤ M)
    (hKM : ∀ x ∈ K, x.1 ^ 2 + x.2 ^ 2 ≤ M ^ 2) (θ s d : ℝ) :
    0 ≤ gK K θ s d ∧ gK K θ s d ≤ wK K θ s ∧
      (M < |s| → gK K θ s d = 0) ∧ (2 * M < |d| → gK K θ s d = 0) := by
  have hnn : 0 ≤ gK K θ s d :=
    integral_nonneg fun u => mul_nonneg (fK_nonneg K θ s u) (fK_nonneg K θ s (u + d))
  have hf_int : Integrable (fK K θ s) := by
    have hm : Measurable (fK K θ s) :=
      (measurable_fK hK).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    exact (integrable_of_bounded_support hm.aestronglyMeasurable hM
      (fun u hu => fK_eq_zero_of_abs_gt hM hKM (Or.inr hu))
      (fun u => by rw [Real.norm_eq_abs, abs_of_nonneg (fK_nonneg K θ s u)]; exact fK_le_one K θ s u)).1
  have hprod_int : Integrable (fun u => fK K θ s u * fK K θ s (u + d)) := by
    have hm1 : Measurable (fK K θ s) :=
      (measurable_fK hK).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hm2 : Measurable (fun u => fK K θ s (u + d)) :=
      hm1.comp (measurable_id.add measurable_const)
    have hm12 : Measurable (fun u => fK K θ s u * fK K θ s (u + d)) := hm1.mul hm2
    exact (integrable_of_bounded_support hm12.aestronglyMeasurable hM (C := 1)
      (fun u hu => by rw [fK_eq_zero_of_abs_gt hM hKM (Or.inr hu), zero_mul])
      (fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (fK_nonneg K θ s u) (fK_nonneg K θ s (u + d)))]
        nlinarith [fK_nonneg K θ s u, fK_le_one K θ s u, fK_nonneg K θ s (u + d), fK_le_one K θ s (u + d)])).1
  have hle : gK K θ s d ≤ wK K θ s := by
    unfold gK wK
    refine integral_mono hprod_int hf_int (fun u => ?_)
    nlinarith [fK_nonneg K θ s u, fK_le_one K θ s (u + d)]
  have hs0 : M < |s| → gK K θ s d = 0 := by
    intro hs
    unfold gK
    have h0 : ∀ u, fK K θ s u * fK K θ s (u + d) = 0 := fun u => by
      simp [fK_eq_zero_of_abs_gt hM hKM (Or.inl hs)]
    simp_rw [h0]; exact integral_zero _ _
  have hd0 : 2 * M < |d| → gK K θ s d = 0 := by
    intro hd
    unfold gK
    have h0 : ∀ u, fK K θ s u * fK K θ s (u + d) = 0 := by
      intro u
      by_cases hu : M < |u|
      · simp [fK_eq_zero_of_abs_gt hM hKM (Or.inr hu)]
      · push Not at hu
        have hud : M < |u + d| := by
          have htri : |d| ≤ |u + d| + |u| := by
            calc |d| = |(u + d) - u| := by ring_nf
              _ ≤ |u + d| + |u| := abs_sub _ _
          linarith
        simp [fK_eq_zero_of_abs_gt hM hKM (Or.inr hud)]
    simp_rw [h0]; exact integral_zero _ _
  exact ⟨hnn, hle, hs0, hd0⟩

private lemma aK_bounds {K : Set (ℝ × ℝ)} (hK : IsCompact K) {M : ℝ} (hM : 0 ≤ M)
    (hKM : ∀ x ∈ K, x.1 ^ 2 + x.2 ^ 2 ≤ M ^ 2) (θ s d : ℝ) :
    0 ≤ aK K θ s d ∧ aK K θ s d ≤ 1 ∧
      (M < |s| → aK K θ s d = 0) ∧ (2 * M < |d| → aK K θ s d = 0) := by
  obtain ⟨hg0, hgw, hgs, hgd⟩ := gK_bounds hK hM hKM θ s d
  obtain ⟨hw0, _, _⟩ := wK_bounds hK hM hKM θ s
  refine ⟨div_nonneg hg0 hw0, ?_, fun hs => by unfold aK; simp [hgs hs], fun hd => by unfold aK; simp [hgd hd]⟩
  unfold aK
  by_cases hw : wK K θ s = 0
  · simp [hw]
  · exact (div_le_one (lt_of_le_of_ne hw0 (Ne.symm hw))).mpr hgw

private lemma measurable_gK {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    Measurable (fun q : ℝ × ℝ × ℝ => gK K q.1 q.2.1 q.2.2) := by
  unfold gK
  have hf := measurable_fK hK
  have h1 : Measurable (fun r : (ℝ × ℝ × ℝ) × ℝ => fK K r.1.1 r.1.2.1 r.2) :=
    hf.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd))
  have h2 : Measurable (fun r : (ℝ × ℝ × ℝ) × ℝ => fK K r.1.1 r.1.2.1 (r.2 + r.1.2.2)) :=
    hf.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk (measurable_snd.add measurable_fst.snd.snd)))
  exact (StronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
    (h1.mul h2).stronglyMeasurable).measurable

private lemma measurable_aK {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    Measurable (fun q : ℝ × ℝ × ℝ => aK K q.1 q.2.1 q.2.2) := by
  unfold aK
  exact (measurable_gK hK).div ((measurable_wK hK).comp (measurable_fst.prodMk measurable_snd.fst))

private lemma measurable_aHat {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    Measurable (fun q : ℝ × ℝ × ℝ => aHat K q.1 q.2.1 q.2.2) := by
  unfold aHat
  simp_rw [Real.fourier_real_eq_integral_exp_smul]
  have h1 : Continuous (fun r : (ℝ × ℝ × ℝ) × ℝ =>
      Complex.exp (↑(-2 * π * r.2 * r.1.2.1) * Complex.I)) := by fun_prop
  have h2 : Measurable (fun r : (ℝ × ℝ × ℝ) × ℝ => (aK K r.1.1 r.2 r.1.2.2 : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      ((measurable_aK hK).comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd.snd)))
  exact (StronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
    (h1.measurable.smul h2).stronglyMeasurable).measurable

private lemma aHat_bounds {K : Set (ℝ × ℝ)} (hK : IsCompact K) {M : ℝ} (hM : 0 ≤ M)
    (hKM : ∀ x ∈ K, x.1 ^ 2 + x.2 ^ 2 ≤ M ^ 2) (θ ξ d : ℝ) :
    ‖aHat K θ ξ d‖ ≤ 2 * M ∧ (2 * M < |d| → aHat K θ ξ d = 0) := by
  constructor
  · unfold aHat
    rw [Real.fourier_real_eq]
    calc ‖∫ s : ℝ, Real.fourierChar (-(s * ξ)) • (aK K θ s d : ℂ)‖
        ≤ ∫ s : ℝ, ‖Real.fourierChar (-(s * ξ)) • (aK K θ s d : ℂ)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ s : ℝ, aK K θ s d := by
          congr 1; ext s
          rw [Circle.norm_smul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (aK_bounds hK hM hKM θ s d).1]
      _ ≤ ∫ s : ℝ, (Icc (-M) M).indicator (fun _ => (1 : ℝ)) s := by
          have ha_int : Integrable (fun s => aK K θ s d) := by
            have hm : Measurable (fun s => aK K θ s d) :=
              (measurable_aK hK).comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
            exact (integrable_of_bounded_support hm.aestronglyMeasurable hM
              (fun s hs => (aK_bounds hK hM hKM θ s d).2.2.1 hs)
              (fun s => by
                rw [Real.norm_eq_abs, abs_of_nonneg (aK_bounds hK hM hKM θ s d).1]
                exact (aK_bounds hK hM hKM θ s d).2.1)).1
          have hind_int : Integrable ((Icc (-M) M).indicator (fun _ => (1 : ℝ))) :=
            (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (hs := measure_Icc_lt_top.ne))
          refine integral_mono ha_int hind_int (fun s => ?_)
          by_cases hs : s ∈ Icc (-M) M
          · simp only [Set.indicator_of_mem hs]; exact (aK_bounds hK hM hKM θ s d).2.1
          · rw [Set.indicator_of_notMem hs]
            have hgt : M < |s| := by
              rw [mem_Icc] at hs; by_contra h; push Not at h; exact hs (abs_le.mp h)
            rw [(aK_bounds hK hM hKM θ s d).2.2.1 hgt]
      _ = 2 * M := by
          rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, mul_one,
              Real.volume_real_Icc_of_le (by linarith)]; ring
  · intro hd
    unfold aHat
    rw [Real.fourier_real_eq]
    have h0 : ∀ s : ℝ, Real.fourierChar (-(s * ξ)) • (aK K θ s d : ℂ) = 0 := fun s => by
      simp [(aK_bounds hK hM hKM θ s d).2.2.2 hd]
    simp_rw [h0]; exact integral_zero _ _

private lemma integrable_aHat_d {K : Set (ℝ × ℝ)} (hK : IsCompact K) (θ ξ : ℝ) :
    Measurable (fun d => aHat K θ ξ d) ∧ Integrable (fun d => aHat K θ ξ d) ∧
      MemLp (fun d => aHat K θ ξ d) 2 volume := by
  obtain ⟨M, hM, hKM⟩ := exists_radius_of_isCompact hK
  have hM0 : 0 ≤ M := by linarith
  have hm : Measurable (fun d => aHat K θ ξ d) :=
    measurable_slice_3 (measurable_aHat hK) θ ξ
  obtain ⟨h1, h2⟩ := integrable_of_bounded_support hm.aestronglyMeasurable (by linarith : 0 ≤ 2 * M)
    (fun d hd => (aHat_bounds hK hM0 hKM θ ξ d).2 hd)
    (fun d => (aHat_bounds hK hM0 hKM θ ξ d).1)
  exact ⟨hm, h1, h2⟩

/-- Identity expressing the inner cosine correlation via wHat and aHat. -/
private lemma innerCos_eq_re_mul {K : Set (ℝ × ℝ)} (hK : IsCompact K) (θ ξ d : ℝ) :
    innerCos K θ ξ d = (star (wHat K θ ξ) * aHat K θ ξ d).re := by
  obtain ⟨M, hM, hKM⟩ := exists_radius_of_isCompact hK
  have hM0 : 0 ≤ M := by linarith
  have hstar_wHat : star (wHat K θ ξ) =
      ∫ t : ℝ, Complex.exp (↑(2 * π * t * ξ) * Complex.I) * (wK K θ t : ℂ) := by
    unfold wHat
    rw [Real.fourier_real_eq_integral_exp_smul]
    change starRingEnd ℂ (∫ t : ℝ, Complex.exp (↑(-2 * π * t * ξ) * Complex.I) • (wK K θ t : ℂ)) = _
    rw [← integral_conj]
    congr 1; ext t
    simp only [smul_eq_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
    congr 2; push_cast; ring
  have hw_t_int : ∀ s : ℝ, Integrable (fun t : ℝ =>
      Complex.exp (↑(2 * π * ξ * (t - s)) * Complex.I) * (wK K θ t : ℂ)) := by
    intro s
    obtain ⟨hw_meas, hw1, _⟩ := integrable_wK_s hK θ
    refine Integrable.mono' (g := fun t => ‖(wK K θ t : ℂ)‖) hw1.norm ?_ ?_
    · exact (by fun_prop : Continuous fun t : ℝ => Complex.exp (↑(2 * π * ξ * (t - s)) * Complex.I)).aestronglyMeasurable.mul
        hw_meas.aestronglyMeasurable
    · filter_upwards with t
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have ha_s_int : Integrable (fun s : ℝ =>
      (aK K θ s d : ℂ) * ∫ t : ℝ, Complex.exp (↑(2 * π * ξ * (t - s)) * Complex.I) * (wK K θ t : ℂ)) := by
    have hma : Measurable (fun s => (aK K θ s d : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (measurable_slice_2 (measurable_aK hK) θ d)
    have hmt : Measurable (fun s : ℝ =>
        ∫ t : ℝ, Complex.exp (↑(2 * π * ξ * (t - s)) * Complex.I) * (wK K θ t : ℂ)) := by
      have h1 : Continuous (fun p : ℝ × ℝ => Complex.exp (↑(2 * π * ξ * (p.2 - p.1)) * Complex.I)) := by
        fun_prop
      have h2 : Measurable (fun p : ℝ × ℝ => (wK K θ p.2 : ℂ)) :=
        (integrable_wK_s hK θ).1.comp measurable_snd
      exact (StronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
        (h1.measurable.mul h2).stronglyMeasurable).measurable
    have hmam : Measurable (fun s : ℝ =>
        (aK K θ s d : ℂ) * ∫ t : ℝ, Complex.exp (↑(2 * π * ξ * (t - s)) * Complex.I) * (wK K θ t : ℂ)) :=
      hma.mul hmt
    refine (integrable_of_bounded_support hmam.aestronglyMeasurable hM0 (C := 4 * M ^ 2)
      (fun s hs => by simp [(aK_bounds hK hM0 hKM θ s d).2.2.1 hs]) (fun s => ?_)).1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (aK_bounds hK hM0 hKM θ s d).1]
    have hinner_bdd : ‖∫ t : ℝ, Complex.exp (↑(2 * π * ξ * (t - s)) * Complex.I) * (wK K θ t : ℂ)‖ ≤ 4 * M ^ 2 := by
      calc _ ≤ ∫ t : ℝ, ‖Complex.exp (↑(2 * π * ξ * (t - s)) * Complex.I) * (wK K θ t : ℂ)‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ t : ℝ, wK K θ t := by
            congr 1; ext t
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (wK_bounds hK hM0 hKM θ t).1]
        _ ≤ ∫ t : ℝ, (Icc (-M) M).indicator (fun _ => (2 * M : ℝ)) t := by
            have hw_r_int : Integrable (fun t => wK K θ t) := by
              have hm : Measurable (fun t => wK K θ t) :=
                (measurable_wK hK).comp (measurable_const.prodMk measurable_id)
              exact (integrable_of_bounded_support hm.aestronglyMeasurable hM0
                (fun t ht => (wK_bounds hK hM0 hKM θ t).2.2 ht)
                (fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (wK_bounds hK hM0 hKM θ t).1]; exact (wK_bounds hK hM0 hKM θ t).2.1)).1
            have hind_int : Integrable ((Icc (-M) M).indicator (fun _ => (2 * M : ℝ))) :=
              (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (hs := measure_Icc_lt_top.ne))
            refine integral_mono hw_r_int hind_int (fun t => ?_)
            by_cases ht : t ∈ Icc (-M) M
            · simp only [Set.indicator_of_mem ht]; exact (wK_bounds hK hM0 hKM θ t).2.1
            · rw [Set.indicator_of_notMem ht]
              have hgt : M < |t| := by rw [mem_Icc] at ht; by_contra h; push Not at h; exact ht (abs_le.mp h)
              rw [(wK_bounds hK hM0 hKM θ t).2.2 hgt]
        _ = 4 * M ^ 2 := by
            rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul,
                Real.volume_real_Icc_of_le (by linarith)]; ring
    have ha1 := (aK_bounds hK hM0 hKM θ s d).2.1
    have ha0 := (aK_bounds hK hM0 hKM θ s d).1
    nlinarith [norm_nonneg (∫ t : ℝ, Complex.exp (↑(2 * π * ξ * (t - s)) * Complex.I) * (wK K θ t : ℂ))]
  have hprod : star (wHat K θ ξ) * aHat K θ ξ d =
      ∫ s : ℝ, (aK K θ s d : ℂ) * ∫ t : ℝ, Complex.exp (↑(2 * π * ξ * (t - s)) * Complex.I) * (wK K θ t : ℂ) := by
    unfold aHat
    rw [Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
    congr 1; ext s
    rw [hstar_wHat, smul_eq_mul, ← integral_mul_const, ← integral_const_mul]
    congr 1; ext t
    have hexp : Complex.exp (↑(2 * π * t * ξ) * Complex.I) * Complex.exp (↑(-2 * π * s * ξ) * Complex.I) =
        Complex.exp (↑(2 * π * ξ * (t - s)) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc Complex.exp (↑(2 * π * t * ξ) * Complex.I) * ↑(wK K θ t) *
          (Complex.exp (↑(-2 * π * s * ξ) * Complex.I) * ↑(aK K θ s d))
        = ↑(aK K θ s d) * ((Complex.exp (↑(2 * π * t * ξ) * Complex.I) *
            Complex.exp (↑(-2 * π * s * ξ) * Complex.I)) * ↑(wK K θ t)) := by ring
      _ = ↑(aK K θ s d) * (Complex.exp (↑(2 * π * ξ * (t - s)) * Complex.I) * ↑(wK K θ t)) := by rw [hexp]
  rw [hprod, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm ha_s_int]
  unfold innerCos
  congr 1; ext s
  rw [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (hw_t_int s)]
  congr 1; ext t
  rw [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

/-- 1D Fourier transform in d of the slice autocorrelation gK equals ‖WK‖^2. -/
private lemma fourier_gK_eq_norm_sq_WK {K : Set (ℝ × ℝ)} (hK : IsCompact K) (θ s z : ℝ) :
    𝓕 (fun d : ℝ => (gK K θ s d : ℂ)) z = ((‖WK K θ s z‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨M, hM, hKM⟩ := exists_radius_of_isCompact hK
  have hM0 : 0 ≤ M := by linarith
  rw [Real.fourier_real_eq_integral_exp_smul]
  have h1 : ∀ d : ℝ, Complex.exp (↑(-2 * π * d * z) * Complex.I) • (gK K θ s d : ℂ) =
      ∫ u : ℝ, Complex.exp (↑(-2 * π * d * z) * Complex.I) *
        ((fK K θ s u : ℂ) * (fK K θ s (u + d) : ℂ)) := by
    intro d
    unfold gK
    have hof : (Complex.ofReal (∫ u : ℝ, fK K θ s u * fK K θ s (u + d))) =
        ∫ u : ℝ, Complex.ofReal (fK K θ s u * fK K θ s (u + d)) := (integral_ofReal).symm
    change Complex.exp (↑(-2 * π * d * z) * Complex.I) *
      Complex.ofReal (∫ u : ℝ, fK K θ s u * fK K θ s (u + d)) = _
    rw [hof, ← integral_const_mul]
    congr 1; ext u; push_cast; rfl
  simp_rw [h1]
  have hint2d : Integrable (Function.uncurry fun d u : ℝ =>
      Complex.exp (↑(-2 * π * d * z) * Complex.I) * ((fK K θ s u : ℂ) * (fK K θ s (u + d) : ℂ)))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    have hmeas : Measurable (fun p : ℝ × ℝ =>
        Complex.exp (↑(-2 * π * p.1 * z) * Complex.I) * ((fK K θ s p.2 : ℂ) * (fK K θ s (p.2 + p.1) : ℂ))) := by
      have hf := measurable_fK hK
      have hm1 : Measurable (fun p : ℝ × ℝ => (fK K θ s p.2 : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          (hf.comp (measurable_const.prodMk (measurable_const.prodMk measurable_snd)))
      have hm2 : Measurable (fun p : ℝ × ℝ => (fK K θ s (p.2 + p.1) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          (hf.comp (measurable_const.prodMk (measurable_const.prodMk (measurable_snd.add measurable_fst))))
      exact (by fun_prop : Continuous fun p : ℝ × ℝ => Complex.exp (↑(-2 * π * p.1 * z) * Complex.I)).measurable.mul
        (hm1.mul hm2)
    have hfin : volume (Icc (-(2 * M)) (2 * M) ×ˢ Icc (-M) M) ≠ ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact (ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top).ne
    refine Integrable.mono' (g := (Icc (-(2 * M)) (2 * M) ×ˢ Icc (-M) M).indicator (fun _ => (1 : ℝ)))
      ((integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mpr (integrableOn_const (hs := hfin)))
      hmeas.aestronglyMeasurable ?_
    filter_upwards with ⟨d, u⟩
    change ‖Complex.exp (↑(-2 * π * d * z) * Complex.I) * ((fK K θ s u : ℂ) * (fK K θ s (u + d) : ℂ))‖ ≤ _
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (fK_nonneg K θ s u),
        abs_of_nonneg (fK_nonneg K θ s (u + d))]
    by_cases hmem : (d, u) ∈ Icc (-(2 * M)) (2 * M) ×ˢ Icc (-M) M
    · simp only [Set.indicator_of_mem hmem]
      nlinarith [fK_nonneg K θ s u, fK_le_one K θ s u, fK_nonneg K θ s (u + d), fK_le_one K θ s (u + d)]
    · rw [Set.indicator_of_notMem hmem]
      by_cases hu : M < |u|
      · rw [fK_eq_zero_of_abs_gt hM0 hKM (Or.inr hu), zero_mul]
      · push Not at hu
        have hd : 2 * M < |d| := by
          simp only [mem_prod, mem_Icc] at hmem
          by_contra hle; push Not at hle
          exact hmem ⟨abs_le.mp hle, abs_le.mp hu⟩
        have hud : M < |u + d| := by
          have htri : |d| ≤ |u + d| + |u| := by
            calc |d| = |(u + d) - u| := by ring_nf
              _ ≤ |u + d| + |u| := abs_sub _ _
          linarith
        rw [fK_eq_zero_of_abs_gt hM0 hKM (Or.inr hud), mul_zero]
  rw [MeasureTheory.integral_integral_swap hint2d]
  have hinner : ∀ u : ℝ,
      (∫ d : ℝ, Complex.exp (↑(-2 * π * d * z) * Complex.I) *
        ((fK K θ s u : ℂ) * (fK K θ s (u + d) : ℂ))) =
        (Complex.exp (↑(2 * π * u * z) * Complex.I) * (fK K θ s u : ℂ)) * WK K θ s z := by
    intro u
    have hsub := MeasureTheory.integral_add_left_eq_self (μ := (volume : Measure ℝ))
      (fun d : ℝ => Complex.exp (↑(-2 * π * d * z) * Complex.I) * ((fK K θ s u : ℂ) * (fK K θ s (u + d) : ℂ))) (-u)
    rw [← hsub]
    unfold WK
    rw [Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
    congr 1; ext v
    simp only [smul_eq_mul, add_neg_cancel_left]
    have hexp : Complex.exp (↑(-2 * π * (-u + v) * z) * Complex.I) =
        Complex.exp (↑(2 * π * u * z) * Complex.I) * Complex.exp (↑(-2 * π * v * z) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]; ring
  simp_rw [hinner]
  rw [integral_mul_const]
  have hstar_W : (∫ u : ℝ, Complex.exp (↑(2 * π * u * z) * Complex.I) * (fK K θ s u : ℂ)) =
      starRingEnd ℂ (WK K θ s z) := by
    unfold WK
    rw [Real.fourier_real_eq_integral_exp_smul, ← integral_conj]
    congr 1; ext u
    simp only [smul_eq_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
    congr 2; push_cast; ring
  rw [hstar_W, Complex.conj_mul', Complex.ofReal_pow]

/-- 1D Fourier transform in d of aK = gK / wK equals HK - wK. -/
private lemma fourier_aK_eq_HK_sub_wK {K : Set (ℝ × ℝ)} (hK : IsCompact K) (θ s z : ℝ) :
    𝓕 (fun d : ℝ => (aK K θ s d : ℂ)) z = (HK K θ s z : ℂ) - (wK K θ s : ℂ) := by
  by_cases hw : wK K θ s = 0
  · have hW0 : WK K θ s z = 0 := by
      have hle := WK_norm_le_wK K θ s z
      rw [hw] at hle
      exact norm_le_zero_iff.mp hle
    have ha0 : (fun d : ℝ => (aK K θ s d : ℂ)) = 0 := by
      ext d; unfold aK; simp [hw]
    rw [ha0, Real.fourier_real_eq_integral_exp_smul]
    simp [HK, hw, hW0]
  · unfold aK
    have hrew : (fun d : ℝ => ((gK K θ s d / wK K θ s : ℝ) : ℂ)) =
        fun d => (wK K θ s : ℂ)⁻¹ * (gK K θ s d : ℂ) := by
      ext d; push_cast; rw [div_eq_inv_mul]
    rw [hrew, Real.fourier_real_eq_integral_exp_smul]
    have hpull : (∫ d : ℝ, Complex.exp (↑(-2 * π * d * z) * Complex.I) • ((wK K θ s : ℂ)⁻¹ * (gK K θ s d : ℂ))) =
        (wK K θ s : ℂ)⁻¹ * 𝓕 (fun d : ℝ => (gK K θ s d : ℂ)) z := by
      rw [Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
      congr 1; ext d; simp only [smul_eq_mul]; ring
    rw [hpull, fourier_gK_eq_norm_sq_WK hK θ s z]
    unfold HK
    push_cast
    rw [div_eq_inv_mul]
    ring

/-- 1D Fourier transform in d of aHat K θ ξ equals HHat K θ ξ - wHat K θ ξ. -/
private lemma fourier_aHat_eq_HHat_sub_wHat {K : Set (ℝ × ℝ)} (hK : IsCompact K) (θ ξ z : ℝ) :
    𝓕 (fun d : ℝ => aHat K θ ξ d) z = HHat K θ ξ z - wHat K θ ξ := by
  obtain ⟨M, hM, hKM⟩ := exists_radius_of_isCompact hK
  have hM0 : 0 ≤ M := by linarith
  rw [Real.fourier_real_eq_integral_exp_smul]
  have h1 : ∀ d : ℝ, Complex.exp (↑(-2 * π * d * z) * Complex.I) • aHat K θ ξ d =
      ∫ s : ℝ, Complex.exp (↑(-2 * π * d * z) * Complex.I) *
        (Complex.exp (↑(-2 * π * s * ξ) * Complex.I) * (aK K θ s d : ℂ)) := by
    intro d
    unfold aHat
    simp_rw [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
    rw [← integral_const_mul]
  simp_rw [h1]
  have hint2d : Integrable (Function.uncurry fun d s : ℝ =>
      Complex.exp (↑(-2 * π * d * z) * Complex.I) *
        (Complex.exp (↑(-2 * π * s * ξ) * Complex.I) * (aK K θ s d : ℂ)))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    have hmeas : Measurable (fun p : ℝ × ℝ =>
        Complex.exp (↑(-2 * π * p.1 * z) * Complex.I) *
          (Complex.exp (↑(-2 * π * p.2 * ξ) * Complex.I) * (aK K θ p.2 p.1 : ℂ))) := by
      have ha : Measurable (fun p : ℝ × ℝ => (aK K θ p.2 p.1 : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          ((measurable_aK hK).comp (measurable_const.prodMk measurable_swap))
      exact (by fun_prop : Continuous fun p : ℝ × ℝ => Complex.exp (↑(-2 * π * p.1 * z) * Complex.I)).measurable.mul
        ((by fun_prop : Continuous fun p : ℝ × ℝ => Complex.exp (↑(-2 * π * p.2 * ξ) * Complex.I)).measurable.mul ha)
    have hfin : volume (Icc (-(2 * M)) (2 * M) ×ˢ Icc (-M) M) ≠ ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact (ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top).ne
    refine Integrable.mono' (g := (Icc (-(2 * M)) (2 * M) ×ˢ Icc (-M) M).indicator (fun _ => (1 : ℝ)))
      ((integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mpr (integrableOn_const (hs := hfin)))
      hmeas.aestronglyMeasurable ?_
    filter_upwards with ⟨d, s⟩
    change ‖Complex.exp (↑(-2 * π * d * z) * Complex.I) *
      (Complex.exp (↑(-2 * π * s * ξ) * Complex.I) * (aK K θ s d : ℂ))‖ ≤ _
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (aK_bounds hK hM0 hKM θ s d).1]
    by_cases hmem : (d, s) ∈ Icc (-(2 * M)) (2 * M) ×ˢ Icc (-M) M
    · simp only [Set.indicator_of_mem hmem]; exact (aK_bounds hK hM0 hKM θ s d).2.1
    · rw [Set.indicator_of_notMem hmem]
      by_cases hs : M < |s|
      · rw [(aK_bounds hK hM0 hKM θ s d).2.2.1 hs]
      · push Not at hs
        have hd : 2 * M < |d| := by
          simp only [mem_prod, mem_Icc] at hmem
          by_contra hle; push Not at hle
          exact hmem ⟨abs_le.mp hle, abs_le.mp hs⟩
        rw [(aK_bounds hK hM0 hKM θ s d).2.2.2 hd]
  rw [MeasureTheory.integral_integral_swap hint2d]
  have hinner : ∀ s : ℝ,
      (∫ d : ℝ, Complex.exp (↑(-2 * π * d * z) * Complex.I) *
        (Complex.exp (↑(-2 * π * s * ξ) * Complex.I) * (aK K θ s d : ℂ))) =
        Complex.exp (↑(-2 * π * s * ξ) * Complex.I) • (HK K θ s z : ℂ) -
          Complex.exp (↑(-2 * π * s * ξ) * Complex.I) • (wK K θ s : ℂ) := by
    intro s
    have hpull : (∫ d : ℝ, Complex.exp (↑(-2 * π * d * z) * Complex.I) *
        (Complex.exp (↑(-2 * π * s * ξ) * Complex.I) * (aK K θ s d : ℂ))) =
        Complex.exp (↑(-2 * π * s * ξ) * Complex.I) * 𝓕 (fun d : ℝ => (aK K θ s d : ℂ)) z := by
      rw [Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
      congr 1; ext d; simp only [smul_eq_mul]; ring
    rw [hpull, fourier_aK_eq_HK_sub_wK hK θ s z]
    simp only [smul_eq_mul]; ring
  simp_rw [hinner]
  obtain ⟨hH_meas, hH1, _⟩ := integrable_HK_s hK θ z
  obtain ⟨hw_meas, hw1, _⟩ := integrable_wK_s hK θ
  have hintH : Integrable (fun s : ℝ => Complex.exp (↑(-2 * π * s * ξ) * Complex.I) • (HK K θ s z : ℂ)) := by
    refine Integrable.mono' (g := fun s => ‖(HK K θ s z : ℂ)‖) hH1.norm ?_ ?_
    · exact (by fun_prop : Continuous fun s : ℝ => Complex.exp (↑(-2 * π * s * ξ) * Complex.I)).aestronglyMeasurable.smul
        hH_meas.aestronglyMeasurable
    · filter_upwards with s; rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hintw : Integrable (fun s : ℝ => Complex.exp (↑(-2 * π * s * ξ) * Complex.I) • (wK K θ s : ℂ)) := by
    refine Integrable.mono' (g := fun s => ‖(wK K θ s : ℂ)‖) hw1.norm ?_ ?_
    · exact (by fun_prop : Continuous fun s : ℝ => Complex.exp (↑(-2 * π * s * ξ) * Complex.I)).aestronglyMeasurable.smul
        hw_meas.aestronglyMeasurable
    · filter_upwards with s; rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [integral_sub hintH hintw]
  unfold HHat wHat
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]

/-- Helper: a continuous compactly supported function on ℝ is L1 cap L2. -/
private lemma integrable_memLp_of_continuous_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hcont : Continuous f) (hcpt : HasCompactSupport f) :
    Integrable f volume ∧ MemLp f 2 volume := by
  obtain ⟨R, hR⟩ := hcpt.isBounded.subset_closedBall (0 : ℝ)
  have hR0 : 0 ≤ max R 0 := le_max_right _ _
  have hsupp : ∀ x : ℝ, max R 0 < |x| → f x = 0 := by
    intro x hx
    by_contra hne
    have hmem : x ∈ tsupport f := subset_tsupport f hne
    have hd : dist x 0 ≤ R := Metric.mem_closedBall.mp (hR hmem)
    rw [Real.dist_eq, sub_zero] at hd
    linarith [le_max_left R 0]
  obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuous hcont
  exact integrable_of_bounded_support hcont.aestronglyMeasurable hR0 hsupp hC

/-- Fourier properties of compactly supported C1 functions vanishing at 0. -/
private lemma fourier_compact_C1_props {ψ : ℝ → ℝ} (hψ_cd : ContDiff ℝ 1 ψ)
    (hψ_cpt : HasCompactSupport ψ) (hψ0 : ψ 0 = 0) :
    let ψC : ℝ → ℂ := fun x => (ψ x : ℂ)
    Integrable ψC volume ∧ MemLp ψC 2 volume ∧
    Integrable (𝓕 ψC) volume ∧ (∫ y : ℝ, 𝓕 ψC y) = 0 ∧
    Integrable (fun y : ℝ => ‖𝓕 ψC y‖ ^ 2) volume ∧
    (∫ y : ℝ, ‖𝓕 ψC y‖ ^ 2) = (∫ x : ℝ, ψ x ^ 2) ∧
    Integrable (fun y : ℝ => (2 * π * y) ^ 2 * ‖𝓕 ψC y‖ ^ 2) volume ∧
    (∫ y : ℝ, (2 * π * y) ^ 2 * ‖𝓕 ψC y‖ ^ 2) = (∫ x : ℝ, deriv ψ x ^ 2) := by
  intro ψC
  have hψ_cont : Continuous ψ := hψ_cd.continuous
  have hψ'_cont : Continuous (deriv ψ) := hψ_cd.continuous_deriv le_rfl
  have hψ_diff : Differentiable ℝ ψ := hψ_cd.differentiable one_ne_zero
  have hψC_cont : Continuous ψC := Complex.continuous_ofReal.comp hψ_cont
  have hψC_cpt : HasCompactSupport ψC := hψ_cpt.comp_left Complex.ofReal_zero
  obtain ⟨hψC1, hψC2⟩ := integrable_memLp_of_continuous_hasCompactSupport hψC_cont hψC_cpt
  have hderiv_eq : deriv ψC = fun x => ((deriv ψ x : ℝ) : ℂ) := by
    ext x
    exact ((hψ_diff x).hasDerivAt.ofReal_comp).deriv
  have hψ'C_cont : Continuous (deriv ψC) := by
    rw [hderiv_eq]; exact Complex.continuous_ofReal.comp hψ'_cont
  have hψ'C_cpt : HasCompactSupport (deriv ψC) := by
    rw [hderiv_eq]
    have hsub : Function.support (deriv ψ) ⊆ tsupport ψ := fun x hx => by
      by_contra hnot; exact hx (deriv_of_notMem_tsupport (f := ψ) hnot)
    exact (HasCompactSupport.of_support_subset_isCompact hψ_cpt hsub).comp_left Complex.ofReal_zero
  obtain ⟨hψ'C1, hψ'C2⟩ := integrable_memLp_of_continuous_hasCompactSupport hψ'C_cont hψ'C_cpt
  have hψC_diff : Differentiable ℝ ψC := fun x => ((hψ_diff x).hasDerivAt.ofReal_comp).differentiableAt
  -- Plancherel for ψC
  obtain ⟨_, hFsq_int, hFsq_eq⟩ := plancherel_L1_L2 hψC1 hψC2
  have hFsq_real : (∫ y : ℝ, ‖𝓕 ψC y‖ ^ 2) = ∫ x : ℝ, ψ x ^ 2 := by
    rw [hFsq_eq]; congr 1; ext x; simp [ψC]
  -- Plancherel for deriv ψC + fourier_deriv
  obtain ⟨_, hF'sq_int, hF'sq_eq⟩ := plancherel_L1_L2 hψ'C1 hψ'C2
  have hfderiv : 𝓕 (deriv ψC) = fun y : ℝ => (2 * π * Complex.I * y) • 𝓕 ψC y :=
    fourier_deriv hψC1 hψC_diff hψ'C1
  have hnorm_deriv : (fun y : ℝ => ‖𝓕 (deriv ψC) y‖ ^ 2) = fun y : ℝ => (2 * π * y) ^ 2 * ‖𝓕 ψC y‖ ^ 2 := by
    ext y
    rw [hfderiv]
    simp only [smul_eq_mul, norm_mul, Complex.norm_I, mul_one, mul_pow]
    congr 1
    simp [sq_abs]
  rw [hnorm_deriv] at hF'sq_int hF'sq_eq
  have hF'sq_real : (∫ y : ℝ, (2 * π * y) ^ 2 * ‖𝓕 ψC y‖ ^ 2) = ∫ x : ℝ, deriv ψ x ^ 2 := by
    rw [hF'sq_eq, hderiv_eq]; congr 1; ext x; simp
  -- Integrability of 𝓕 ψC via AM-GM against (1 + (2πy)^2)⁻¹ + (1 + (2πy)^2) ‖𝓕 ψC y‖^2
  have hF_cont : Continuous (𝓕 ψC) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hψC1
  have hF_int : Integrable (𝓕 ψC) volume := by
    have hinv_int : Integrable (fun y : ℝ => (1 + (2 * π * y) ^ 2)⁻¹) volume :=
      integrable_inv_one_add_sq.comp_mul_left' (by positivity : (2 * π : ℝ) ≠ 0)
    have hdom_int : Integrable (fun y : ℝ => (1 / 2 : ℝ) *
        ((1 + (2 * π * y) ^ 2)⁻¹ + (‖𝓕 ψC y‖ ^ 2 + (2 * π * y) ^ 2 * ‖𝓕 ψC y‖ ^ 2))) volume :=
      (hinv_int.add (hFsq_int.add hF'sq_int)).const_mul (1 / 2)
    refine Integrable.mono' hdom_int hF_cont.aestronglyMeasurable ?_
    filter_upwards with y
    have hw_pos : 0 < 1 + (2 * π * y) ^ 2 := by positivity
    have hsq : 0 ≤ (1 - (1 + (2 * π * y) ^ 2) * ‖𝓕 ψC y‖) ^ 2 := sq_nonneg _
    have hmul : 2 * (1 + (2 * π * y) ^ 2) * ‖𝓕 ψC y‖ ≤
        1 + (1 + (2 * π * y) ^ 2) ^ 2 * ‖𝓕 ψC y‖ ^ 2 := by nlinarith
    have hdiv : ‖𝓕 ψC y‖ ≤ (1 / 2) * ((1 + (2 * π * y) ^ 2)⁻¹ + (1 + (2 * π * y) ^ 2) * ‖𝓕 ψC y‖ ^ 2) := by
      have h1 : 2 * (1 + (2 * π * y) ^ 2) * ‖𝓕 ψC y‖ ≤
          2 * (1 + (2 * π * y) ^ 2) * ((1 / 2) * ((1 + (2 * π * y) ^ 2)⁻¹ + (1 + (2 * π * y) ^ 2) * ‖𝓕 ψC y‖ ^ 2)) := by
        have hring : 2 * (1 + (2 * π * y) ^ 2) * ((1 / 2) * ((1 + (2 * π * y) ^ 2)⁻¹ + (1 + (2 * π * y) ^ 2) * ‖𝓕 ψC y‖ ^ 2)) =
            1 + (1 + (2 * π * y) ^ 2) ^ 2 * ‖𝓕 ψC y‖ ^ 2 := by
          field_simp [hw_pos.ne']
        linarith
      nlinarith
    linarith
  -- Mean zero from Fourier inversion at 0
  have hmean0 : (∫ y : ℝ, 𝓕 ψC y) = 0 := by
    have hinv := congrFun (hψC_cont.fourierInv_fourier_eq hψC1 hF_int) 0
    rw [Real.fourierInv_eq] at hinv
    simp only [inner_zero_right, AddChar.map_zero_eq_one, one_smul] at hinv
    rw [hinv]; simp [ψC, hψ0]
  exact ⟨hψC1, hψC2, hF_int, hmean0, hFsq_int, hFsq_real, hF'sq_int, hF'sq_real⟩

/-- Pointwise enorm bound on Jinner in terms of wHat, 𝓕 ψC, and HHat. -/
private lemma Jinner_enorm_le_fourier_H {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    {ψ : ℝ → ℝ} (hψ_cd : ContDiff ℝ 1 ψ) (hψ_cpt : HasCompactSupport ψ) (hψ0 : ψ 0 = 0)
    (θ ξ : ℝ) (hξ : ξ ≠ 0) :
    let α : ℝ := 4 * π * |ξ|
    let ψC : ℝ → ℂ := fun x => (ψ x : ℂ)
    ENNReal.ofReal |Jinner K ψ θ ξ| ≤
      ∫⁻ z : ℝ, ENNReal.ofReal (‖wHat K θ ξ‖ * (α ^ 2 * ‖𝓕 ψC (α * z)‖) * ‖HHat K θ ξ z‖) := by
  intro α ψC
  have hα : 0 < α := by dsimp only [α]; positivity
  obtain ⟨hψC1, hψC2, hF_int, hmean0, _, _, _, _⟩ := fourier_compact_C1_props hψ_cd hψ_cpt hψ0
  let ψα : ℝ → ℂ := fun d => ((α * ψ (d / α) : ℝ) : ℂ)
  have hψα_cont : Continuous ψα :=
    Complex.continuous_ofReal.comp (continuous_const.mul (hψ_cd.continuous.comp (continuous_id.div_const α)))
  have hψα_cpt : HasCompactSupport ψα := by
    have hcomp : HasCompactSupport (fun d : ℝ => ψ (d / α)) := by
      have heq : (fun d : ℝ => ψ (d / α)) = fun d => ψ (α⁻¹ * d) := by ext d; rw [div_eq_inv_mul]
      rw [heq]
      exact hψ_cpt.comp_homeomorph (Homeomorph.mulLeft₀ α⁻¹ (inv_ne_zero hα.ne'))
    exact (hcomp.mul_left).comp_left Complex.ofReal_zero
  obtain ⟨hψα1, hψα2⟩ := integrable_memLp_of_continuous_hasCompactSupport hψα_cont hψα_cpt
  obtain ⟨_, ha1, ha2⟩ := integrable_aHat_d hK θ ξ
  -- Fourier transform of ψα
  have hFψα : ∀ z : ℝ, 𝓕 ψα z = ((α ^ 2 : ℝ) : ℂ) * 𝓕 ψC (α * z) := by
    intro z
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hrew : (fun d : ℝ => Complex.exp (↑(-2 * π * d * z) * Complex.I) • ψα d) =
        fun d => (α : ℂ) * (fun u : ℝ => Complex.exp (↑(-2 * π * u * (α * z)) * Complex.I) • ψC u) (d / α) := by
      ext d
      have hmul : -2 * π * d * z = -2 * π * (d / α) * (α * z) := by field_simp [hα.ne']
      simp only [ψα, ψC, smul_eq_mul]
      rw [hmul, Complex.ofReal_mul α (ψ (d / α))]; ring
    rw [hrew, integral_const_mul,
        Measure.integral_comp_div (fun u : ℝ => Complex.exp (↑(-2 * π * u * (α * z)) * Complex.I) • ψC u) α,
        abs_of_pos hα, Complex.real_smul, ← mul_assoc, Real.fourier_real_eq_integral_exp_smul]
    congr 1; push_cast; ring
  -- Express Jinner as Re (star (wHat) * ∫ d, star (ψα d) * aHat K θ ξ d)
  have hJ_re : Jinner K ψ θ ξ = (star (wHat K θ ξ) * ∫ d : ℝ, star (ψα d) * aHat K θ ξ d).re := by
    have hint_prod : Integrable (fun d : ℝ => star (ψα d) * aHat K θ ξ d) :=
      (hψα2.star).integrable_mul ha2
    have hmul_int : Integrable (fun d : ℝ => star (wHat K θ ξ) * (star (ψα d) * aHat K θ ξ d)) :=
      hint_prod.const_mul _
    rw [← integral_const_mul, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hmul_int]
    unfold Jinner
    congr 1; ext d
    rw [innerCos_eq_re_mul hK θ ξ d, Complex.reCLM_apply]
    have hst_real : star (ψα d) = ((α * ψ (d / α) : ℝ) : ℂ) := by
      dsimp only [ψα]; exact Complex.conj_ofReal _
    rw [hst_real]
    have hcomm : star (wHat K θ ξ) * (((α * ψ (d / α) : ℝ) : ℂ) * aHat K θ ξ d) =
        ((α * ψ (d / α) : ℝ) : ℂ) * (star (wHat K θ ξ) * aHat K θ ξ d) := by ring
    rw [hcomm]
    change α * ψ (d / α) * (star (wHat K θ ξ) * aHat K θ ξ d).re =
      (((α * ψ (d / α) : ℝ) : ℂ) * (star (wHat K θ ξ) * aHat K θ ξ d)).re
    symm
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  -- Apply Parseval in d ↔ z and subtract the mean-zero wHat term
  obtain ⟨hpars_int, hpars_eq⟩ := parseval_L1_L2 hψα1 hψα2 ha1 ha2
  have hFψα_int : Integrable (fun z : ℝ => star (𝓕 ψα z)) volume := by
    have hrew : (fun z : ℝ => star (𝓕 ψα z)) = fun z => ((α ^ 2 : ℝ) : ℂ) * Complex.conjCLE.toContinuousLinearMap (𝓕 ψC (α * z)) := by
      ext z; rw [hFψα z]; simp [Complex.conj_ofReal]
    rw [hrew]
    exact (Complex.conjCLE.toContinuousLinearMap.integrable_comp (hF_int.comp_mul_left' hα.ne')).const_mul _
  have hFψα_mean0 : (∫ z : ℝ, star (𝓕 ψα z)) = 0 := by
    have hrew : (fun z : ℝ => star (𝓕 ψα z)) = fun z => ((α ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (𝓕 ψC (α * z)) := by
      ext z; rw [hFψα z]; simp [Complex.conj_ofReal]
    rw [hrew, integral_const_mul, integral_conj, Measure.integral_comp_mul_left (𝓕 ψC) α, hmean0]
    simp
  have hpars_H : (∫ d : ℝ, star (ψα d) * aHat K θ ξ d) =
      ∫ z : ℝ, star (𝓕 ψα z) * HHat K θ ξ z := by
    rw [← hpars_eq]
    have hsub_eq : (fun z : ℝ => star (𝓕 ψα z) * 𝓕 (fun d => aHat K θ ξ d) z) =
        fun z => star (𝓕 ψα z) * HHat K θ ξ z - star (𝓕 ψα z) * wHat K θ ξ := by
      ext z; rw [fourier_aHat_eq_HHat_sub_wHat hK θ ξ z, mul_sub]
    rw [hsub_eq] at hpars_int ⊢
    have hterm2_int : Integrable (fun z : ℝ => star (𝓕 ψα z) * wHat K θ ξ) volume :=
      hFψα_int.mul_const _
    have hterm1_int : Integrable (fun z : ℝ => star (𝓕 ψα z) * HHat K θ ξ z) volume := by
      have hadd := hpars_int.add hterm2_int
      refine hadd.congr (Filter.Eventually.of_forall fun z => ?_)
      change (star (𝓕 ψα z) * HHat K θ ξ z - star (𝓕 ψα z) * wHat K θ ξ) + star (𝓕 ψα z) * wHat K θ ξ = _
      ring
    rw [integral_sub hterm1_int hterm2_int, integral_mul_const, hFψα_mean0, zero_mul, sub_zero]
  rw [hJ_re, hpars_H]
  have hre_le : |(star (wHat K θ ξ) * ∫ z : ℝ, star (𝓕 ψα z) * HHat K θ ξ z).re| ≤
      ‖wHat K θ ξ‖ * ‖∫ z : ℝ, star (𝓕 ψα z) * HHat K θ ξ z‖ := by
    calc _ ≤ ‖star (wHat K θ ξ) * ∫ z : ℝ, star (𝓕 ψα z) * HHat K θ ξ z‖ := Complex.abs_re_le_norm _
      _ = ‖wHat K θ ξ‖ * ‖∫ z : ℝ, star (𝓕 ψα z) * HHat K θ ξ z‖ := by rw [norm_mul, norm_star]
  calc ENNReal.ofReal |(star (wHat K θ ξ) * ∫ z : ℝ, star (𝓕 ψα z) * HHat K θ ξ z).re|
      ≤ ENNReal.ofReal (‖wHat K θ ξ‖ * ‖∫ z : ℝ, star (𝓕 ψα z) * HHat K θ ξ z‖) :=
        ENNReal.ofReal_le_ofReal hre_le
    _ = ENNReal.ofReal ‖wHat K θ ξ‖ * ‖∫ z : ℝ, star (𝓕 ψα z) * HHat K θ ξ z‖ₑ := by
        rw [ENNReal.ofReal_mul (norm_nonneg _)]; congr 1; exact ofReal_norm _
    _ ≤ ENNReal.ofReal ‖wHat K θ ξ‖ * ∫⁻ z : ℝ, ‖star (𝓕 ψα z) * HHat K θ ξ z‖ₑ :=
        mul_le_mul' le_rfl (enorm_integral_le_lintegral_enorm _)
    _ = ∫⁻ z : ℝ, ENNReal.ofReal ‖wHat K θ ξ‖ * ‖star (𝓕 ψα z) * HHat K θ ξ z‖ₑ :=
        (lintegral_const_mul' (ENNReal.ofReal ‖wHat K θ ξ‖) _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ z : ℝ, ENNReal.ofReal (‖wHat K θ ξ‖ * (α ^ 2 * ‖𝓕 ψC (α * z)‖) * ‖HHat K θ ξ z‖) := by
        congr 1; ext z
        rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
        congr 1
        rw [norm_mul, norm_star, hFψα z, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (sq_nonneg α)]
        ring

/-- Pointwise (θ, ξ) AM-GM bound on |Jinner K ψ θ ξ| before integrating over (θ, ξ). -/
private lemma Jinner_amgm_slice {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    {ψ : ℝ → ℝ} (hψ_cd : ContDiff ℝ 1 ψ) (hψ_cpt : HasCompactSupport ψ) (hψ0 : ψ 0 = 0)
    {t lam : ℝ} (ht : 0 < t) (hlam : 0 < lam) (θ ξ : ℝ) :
    let L : ℝ := 4 * π
    let b : ℝ := 2 * π * L * t
    let E : ℝ := (∫ x : ℝ, ψ x ^ 2) + t ^ 2 * (∫ x : ℝ, deriv ψ x ^ 2)
    ENNReal.ofReal |Jinner K ψ θ ξ| ≤
      ENNReal.ofReal (lam / 2) * (∫⁻ z : ℝ, ENNReal.ofReal (Qker b ξ z * ‖HHat K θ ξ z‖ ^ 2)) +
        ENNReal.ofReal (1 / (2 * lam) * L ^ 3 * E) * ENNReal.ofReal (|ξ| * ‖wHat K θ ξ‖ ^ 2) := by
  intro L b E
  let ψC : ℝ → ℂ := fun x => (ψ x : ℂ)
  have hL : 0 < L := by dsimp only [L]; positivity
  have hE0 : 0 ≤ E := add_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (mul_nonneg (sq_nonneg t) (integral_nonneg fun _ => sq_nonneg _))
  obtain ⟨_, _, _, _, hFsq_int, hFsq_eq, hF'sq_int, hF'sq_eq⟩ := fourier_compact_C1_props hψ_cd hψ_cpt hψ0
  by_cases hξ : ξ = 0
  · have hJ0 : Jinner K ψ θ 0 = 0 := by unfold Jinner; simp
    subst hξ; rw [hJ0, abs_zero, ENNReal.ofReal_zero]; exact bot_le
  · have hα : 0 < L * |ξ| := mul_pos hL (abs_pos.mpr hξ)
    have hEz : (∫⁻ z : ℝ, ENNReal.ofReal ((L * |ξ|) * (1 + t ^ 2 * (2 * π * (L * |ξ| * z)) ^ 2) *
        ‖𝓕 ψC (L * |ξ| * z)‖ ^ 2)) = ENNReal.ofReal E := by
      have hE_int : Integrable (fun y : ℝ => (1 + t ^ 2 * (2 * π * y) ^ 2) * ‖𝓕 ψC y‖ ^ 2) volume := by
        have hrew : (fun y : ℝ => (1 + t ^ 2 * (2 * π * y) ^ 2) * ‖𝓕 ψC y‖ ^ 2) =
            fun y => ‖𝓕 ψC y‖ ^ 2 + t ^ 2 * ((2 * π * y) ^ 2 * ‖𝓕 ψC y‖ ^ 2) := by ext y; ring
        rw [hrew]; exact hFsq_int.add (hF'sq_int.const_mul (t ^ 2))
      have hE_eq : (∫ y : ℝ, (1 + t ^ 2 * (2 * π * y) ^ 2) * ‖𝓕 ψC y‖ ^ 2) = E := by
        have hrew : (fun y : ℝ => (1 + t ^ 2 * (2 * π * y) ^ 2) * ‖𝓕 ψC y‖ ^ 2) =
            fun y => ‖𝓕 ψC y‖ ^ 2 + t ^ 2 * ((2 * π * y) ^ 2 * ‖𝓕 ψC y‖ ^ 2) := by ext y; ring
        rw [hrew, integral_add hFsq_int (hF'sq_int.const_mul (t ^ 2)), integral_const_mul, hFsq_eq, hF'sq_eq]
      have hz_int : Integrable (fun z : ℝ => (L * |ξ|) * ((1 + t ^ 2 * (2 * π * (L * |ξ| * z)) ^ 2) *
          ‖𝓕 ψC (L * |ξ| * z)‖ ^ 2)) volume :=
        (hE_int.comp_mul_left' hα.ne').const_mul (L * |ξ|)
      have hz_eq : (∫ z : ℝ, (L * |ξ|) * ((1 + t ^ 2 * (2 * π * (L * |ξ| * z)) ^ 2) *
          ‖𝓕 ψC (L * |ξ| * z)‖ ^ 2)) = E := by
        rw [integral_const_mul, Measure.integral_comp_mul_left
            (fun y => (1 + t ^ 2 * (2 * π * y) ^ 2) * ‖𝓕 ψC y‖ ^ 2) (L * |ξ|),
            abs_inv, abs_of_pos hα, smul_eq_mul, hE_eq]
        field_simp [hα.ne']
      have hrew2 : ∀ z : ℝ, (L * |ξ|) * (1 + t ^ 2 * (2 * π * (L * |ξ| * z)) ^ 2) * ‖𝓕 ψC (L * |ξ| * z)‖ ^ 2 =
          (L * |ξ|) * ((1 + t ^ 2 * (2 * π * (L * |ξ| * z)) ^ 2) * ‖𝓕 ψC (L * |ξ| * z)‖ ^ 2) := fun z => by ring
      simp_rw [hrew2]
      rw [← ofReal_integral_eq_lintegral_ofReal hz_int (Filter.Eventually.of_forall fun _ => by positivity), hz_eq]
    have hpoint : ∀ z : ℝ,
        ENNReal.ofReal (‖wHat K θ ξ‖ * ((L * |ξ|) ^ 2 * ‖𝓕 ψC (L * |ξ| * z)‖) * ‖HHat K θ ξ z‖) ≤
          ENNReal.ofReal (lam / 2) * ENNReal.ofReal (Qker b ξ z * ‖HHat K θ ξ z‖ ^ 2) +
            ENNReal.ofReal (1 / (2 * lam) * L ^ 3 * (|ξ| * ‖wHat K θ ξ‖ ^ 2)) *
              ENNReal.ofReal ((L * |ξ|) * (1 + t ^ 2 * (2 * π * (L * |ξ| * z)) ^ 2) * ‖𝓕 ψC (L * |ξ| * z)‖ ^ 2) := by
      intro z
      have hc2_nn : 0 ≤ 1 / (2 * lam) * L ^ 3 * (|ξ| * ‖wHat K θ ξ‖ ^ 2) := by positivity
      have hF_nn : 0 ≤ (L * |ξ|) * (1 + t ^ 2 * (2 * π * (L * |ξ| * z)) ^ 2) * ‖𝓕 ψC (L * |ξ| * z)‖ ^ 2 :=
        mul_nonneg (mul_nonneg hα.le (by positivity)) (sq_nonneg _)
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc2_nn,
          ← ENNReal.ofReal_add (mul_nonneg (by positivity) (mul_nonneg (Qker_nonneg b ξ z) (sq_nonneg _)))
            (mul_nonneg hc2_nn hF_nn)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hQ_pos : 0 < Qker b ξ z := by
        unfold Qker; exact div_pos (sq_pos_of_ne_zero hξ) (by positivity)
      let u : ℝ := ‖HHat K θ ξ z‖
      let v : ℝ := ‖wHat K θ ξ‖ * ((L * |ξ|) ^ 2 * ‖𝓕 ψC (L * |ξ| * z)‖)
      have hident : v ^ 2 / Qker b ξ z =
          L ^ 3 * (|ξ| * ‖wHat K θ ξ‖ ^ 2) *
            ((L * |ξ|) * (1 + t ^ 2 * (2 * π * (L * |ξ| * z)) ^ 2) * ‖𝓕 ψC (L * |ξ| * z)‖ ^ 2) := by
        dsimp only [v, Qker, b]
        have hsqξ : |ξ| ^ 2 = ξ ^ 2 := sq_abs ξ
        have hden : ξ ^ 2 ≠ 0 := pow_ne_zero 2 hξ
        have h1b : 1 + (2 * π * L * t) ^ 2 * ξ ^ 2 * z ^ 2 = 1 + t ^ 2 * (2 * π * (L * |ξ| * z)) ^ 2 := by
          have h1 : (2 * π * (L * |ξ| * z)) ^ 2 = (2 * π * L) ^ 2 * |ξ| ^ 2 * z ^ 2 := by ring
          rw [h1, hsqξ]; ring
        rw [div_div_eq_mul_div, h1b, mul_pow, mul_pow, ← pow_mul]
        have h4 : (L * |ξ|) ^ (2 * 2) = L ^ 4 * (|ξ| ^ 2 * |ξ| ^ 2) := by ring
        rw [h4, hsqξ]
        field_simp [hden]
        rw [hsqξ]
      have hamgm : v * u ≤ (lam / 2) * (Qker b ξ z * u ^ 2) + (1 / (2 * lam)) * (v ^ 2 / Qker b ξ z) := by
        have hsq : 0 ≤ (lam * Qker b ξ z * u - v) ^ 2 := sq_nonneg _
        have h2lq : 0 < 2 * lam * Qker b ξ z := by positivity
        have hclear : 2 * lam * Qker b ξ z * (v * u) ≤
            2 * lam * Qker b ξ z * ((lam / 2) * (Qker b ξ z * u ^ 2) + (1 / (2 * lam)) * (v ^ 2 / Qker b ξ z)) := by
          have hring : 2 * lam * Qker b ξ z * ((lam / 2) * (Qker b ξ z * u ^ 2) + (1 / (2 * lam)) * (v ^ 2 / Qker b ξ z)) =
              (lam * Qker b ξ z * u) ^ 2 + v ^ 2 := by
            field_simp [hlam.ne', hQ_pos.ne']
          nlinarith
        nlinarith
      rw [hident] at hamgm
      have hring2 : (1 / (2 * lam)) * (L ^ 3 * (|ξ| * ‖wHat K θ ξ‖ ^ 2) *
          ((L * |ξ|) * (1 + t ^ 2 * (2 * π * (L * |ξ| * z)) ^ 2) * ‖𝓕 ψC (L * |ξ| * z)‖ ^ 2)) =
          1 / (2 * lam) * L ^ 3 * (|ξ| * ‖wHat K θ ξ‖ ^ 2) *
            ((L * |ξ|) * (1 + t ^ 2 * (2 * π * (L * |ξ| * z)) ^ 2) * ‖𝓕 ψC (L * |ξ| * z)‖ ^ 2) := by ring
      linarith
    have hm1 : Measurable (fun z : ℝ => ENNReal.ofReal (lam / 2) * ENNReal.ofReal (Qker b ξ z * ‖HHat K θ ξ z‖ ^ 2)) := by
      have h1 : Measurable (fun z : ℝ => HHat K θ ξ z) :=
        measurable_slice_3 (measurable_HHat hK) θ ξ
      have h2 : Measurable (fun z : ℝ => Qker b ξ z) :=
        (measurable_Qker b).comp (measurable_const.prodMk measurable_id)
      exact measurable_const.mul (ENNReal.measurable_ofReal.comp (h2.mul (h1.norm.pow_const 2)))
    calc ENNReal.ofReal |Jinner K ψ θ ξ|
        ≤ ∫⁻ z : ℝ, ENNReal.ofReal (‖wHat K θ ξ‖ * ((L * |ξ|) ^ 2 * ‖𝓕 ψC (L * |ξ| * z)‖) * ‖HHat K θ ξ z‖) :=
          Jinner_enorm_le_fourier_H hK hψ_cd hψ_cpt hψ0 θ ξ hξ
      _ ≤ ∫⁻ z : ℝ, (ENNReal.ofReal (lam / 2) * ENNReal.ofReal (Qker b ξ z * ‖HHat K θ ξ z‖ ^ 2) +
            ENNReal.ofReal (1 / (2 * lam) * L ^ 3 * (|ξ| * ‖wHat K θ ξ‖ ^ 2)) *
              ENNReal.ofReal ((L * |ξ|) * (1 + t ^ 2 * (2 * π * (L * |ξ| * z)) ^ 2) * ‖𝓕 ψC (L * |ξ| * z)‖ ^ 2)) :=
          lintegral_mono hpoint
      _ = (∫⁻ z : ℝ, ENNReal.ofReal (lam / 2) * ENNReal.ofReal (Qker b ξ z * ‖HHat K θ ξ z‖ ^ 2)) +
            ∫⁻ z : ℝ, ENNReal.ofReal (1 / (2 * lam) * L ^ 3 * (|ξ| * ‖wHat K θ ξ‖ ^ 2)) *
              ENNReal.ofReal ((L * |ξ|) * (1 + t ^ 2 * (2 * π * (L * |ξ| * z)) ^ 2) * ‖𝓕 ψC (L * |ξ| * z)‖ ^ 2) :=
          lintegral_add_left hm1 _
      _ = ENNReal.ofReal (lam / 2) * (∫⁻ z : ℝ, ENNReal.ofReal (Qker b ξ z * ‖HHat K θ ξ z‖ ^ 2)) +
            ENNReal.ofReal (1 / (2 * lam) * L ^ 3 * (|ξ| * ‖wHat K θ ξ‖ ^ 2)) * ENNReal.ofReal E := by
          rw [lintegral_const_mul' (ENNReal.ofReal (lam / 2)) _ ENNReal.ofReal_ne_top,
              lintegral_const_mul' (ENNReal.ofReal (1 / (2 * lam) * L ^ 3 * (|ξ| * ‖wHat K θ ξ‖ ^ 2))) _ ENNReal.ofReal_ne_top,
              hEz]
      _ = ENNReal.ofReal (lam / 2) * (∫⁻ z : ℝ, ENNReal.ofReal (Qker b ξ z * ‖HHat K θ ξ z‖ ^ 2)) +
            ENNReal.ofReal (1 / (2 * lam) * L ^ 3 * E) * ENNReal.ofReal (|ξ| * ‖wHat K θ ξ‖ ^ 2) := by
          congr 1
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (mul_nonneg (by positivity) hE0)]
          congr 1; ring

/-- AM-GM weighted lintegral bound on |Jinner K ψ θ ξ| for compactly supported C1 ψ. -/
private lemma lintegral_Jinner_le_amgm {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    {ψ : ℝ → ℝ} (hψ_cd : ContDiff ℝ 1 ψ) (hψ_cpt : HasCompactSupport ψ) (hψ0 : ψ 0 = 0)
    {t lam : ℝ} (ht : 0 < t) (hlam : 0 < lam) :
    (∫⁻ θ in Ioc (0 : ℝ) π, ∫⁻ ξ : ℝ, ENNReal.ofReal |Jinner K ψ θ ξ|) ≤
      ENNReal.ofReal ((lam / 2) * (5 * π * volume.real K / (2 * π * (4 * π) * t)) +
        (1 / (2 * lam)) * ((4 * π) ^ 3 * volume.real K *
          ((∫ x : ℝ, ψ x ^ 2) + t ^ 2 * (∫ x : ℝ, deriv ψ x ^ 2)))) := by
  let L : ℝ := 4 * π
  let b : ℝ := 2 * π * L * t
  let E : ℝ := (∫ x : ℝ, ψ x ^ 2) + t ^ 2 * (∫ x : ℝ, deriv ψ x ^ 2)
  have hb : 0 < b := by dsimp only [b, L]; positivity
  have hE0 : 0 ≤ E := add_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (mul_nonneg (sq_nonneg t) (integral_nonneg fun _ => sq_nonneg _))
  have hmH3 : Measurable (fun r : (ℝ × ℝ) × ℝ =>
      ENNReal.ofReal (Qker b r.1.2 r.2 * ‖HHat K r.1.1 r.1.2 r.2‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_Qker b).comp (measurable_fst.snd.prodMk measurable_snd)).mul
        ((measurable_reassoc (measurable_HHat hK)).norm.pow_const 2))
  have hmH_ξ : ∀ θ : ℝ, Measurable (fun ξ : ℝ =>
      ENNReal.ofReal (lam / 2) * ∫⁻ z : ℝ, ENNReal.ofReal (Qker b ξ z * ‖HHat K θ ξ z‖ ^ 2)) := fun θ =>
    measurable_const.mul (hmH3.lintegral_prod_right'.comp (measurable_const.prodMk measurable_id))
  have hmH_θ : Measurable (fun θ : ℝ =>
      ENNReal.ofReal (lam / 2) * ∫⁻ ξ : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal (Qker b ξ z * ‖HHat K θ ξ z‖ ^ 2)) :=
    measurable_const.mul hmH3.lintegral_prod_right'.lintegral_prod_right'
  have hstep1 : ∀ θ : ℝ,
      (∫⁻ ξ : ℝ, ENNReal.ofReal |Jinner K ψ θ ξ|) ≤
        ENNReal.ofReal (lam / 2) * (∫⁻ ξ : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal (Qker b ξ z * ‖HHat K θ ξ z‖ ^ 2)) +
          ENNReal.ofReal (1 / (2 * lam) * L ^ 3 * E) * ∫⁻ ξ : ℝ, ENNReal.ofReal (|ξ| * ‖wHat K θ ξ‖ ^ 2) := by
    intro θ
    calc _ ≤ ∫⁻ ξ : ℝ, (ENNReal.ofReal (lam / 2) * (∫⁻ z : ℝ, ENNReal.ofReal (Qker b ξ z * ‖HHat K θ ξ z‖ ^ 2)) +
              ENNReal.ofReal (1 / (2 * lam) * L ^ 3 * E) * ENNReal.ofReal (|ξ| * ‖wHat K θ ξ‖ ^ 2)) :=
            lintegral_mono (fun ξ => Jinner_amgm_slice hK hψ_cd hψ_cpt hψ0 ht hlam θ ξ)
      _ = _ := by
            rw [lintegral_add_left (hmH_ξ θ),
                lintegral_const_mul' (ENNReal.ofReal (lam / 2)) _ ENNReal.ofReal_ne_top,
                lintegral_const_mul' (ENNReal.ofReal (1 / (2 * lam) * L ^ 3 * E)) _ ENNReal.ofReal_ne_top]
  calc (∫⁻ θ in Ioc (0 : ℝ) π, ∫⁻ ξ : ℝ, ENNReal.ofReal |Jinner K ψ θ ξ|)
      ≤ ∫⁻ θ in Ioc (0 : ℝ) π,
          (ENNReal.ofReal (lam / 2) * (∫⁻ ξ : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal (Qker b ξ z * ‖HHat K θ ξ z‖ ^ 2)) +
            ENNReal.ofReal (1 / (2 * lam) * L ^ 3 * E) * ∫⁻ ξ : ℝ, ENNReal.ofReal (|ξ| * ‖wHat K θ ξ‖ ^ 2)) :=
        lintegral_mono hstep1
    _ = ENNReal.ofReal (lam / 2) *
          (∫⁻ θ in Ioc (0 : ℝ) π, ∫⁻ ξ : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal (Qker b ξ z * ‖HHat K θ ξ z‖ ^ 2)) +
        ENNReal.ofReal (1 / (2 * lam) * L ^ 3 * E) *
          (∫⁻ θ in Ioc (0 : ℝ) π, ∫⁻ ξ : ℝ, ENNReal.ofReal (|ξ| * ‖wHat K θ ξ‖ ^ 2)) := by
        rw [lintegral_add_left hmH_θ,
            lintegral_const_mul' (ENNReal.ofReal (lam / 2)) _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' (ENNReal.ofReal (1 / (2 * lam) * L ^ 3 * E)) _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (lam / 2) * ENNReal.ofReal (5 * π * volume.real K / b) +
        ENNReal.ofReal (1 / (2 * lam) * L ^ 3 * E) * ENNReal.ofReal (volume.real K) := by
        rw [lintegral_wHat_energy hK]
        exact add_le_add (mul_le_mul' le_rfl (weighted_plancherel_H hK hb)) le_rfl
    _ = ENNReal.ofReal ((lam / 2) * (5 * π * volume.real K / b) +
          (1 / (2 * lam)) * (L ^ 3 * volume.real K * E)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (mul_nonneg (by positivity) hE0),
            ← ENNReal.ofReal_add (by positivity) (mul_nonneg (mul_nonneg (by positivity) hE0) (by positivity))]
        congr 1; ring

/-- H3 holds for every compactly supported C1 function ψ vanishing at 0. -/
private lemma H3_of_compactSupport {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    {ψ : ℝ → ℝ} (hψ_cd : ContDiff ℝ 1 ψ) (hψ_cpt : HasCompactSupport ψ) (hψ0 : ψ 0 = 0)
    {t : ℝ} (ht : 0 < t) :
    2 * t * Jval K ψ ^ 2 ≤ 5 * (4 * π) ^ 2 * (volume.real K) ^ 2 *
      ((∫ x : ℝ, ψ x ^ 2) + t ^ 2 * (∫ x : ℝ, deriv ψ x ^ 2)) := by
  let A : ℝ := 5 * π * volume.real K / (2 * π * (4 * π) * t)
  let E : ℝ := (∫ x : ℝ, ψ x ^ 2) + t ^ 2 * (∫ x : ℝ, deriv ψ x ^ 2)
  let B : ℝ := (4 * π) ^ 3 * volume.real K * E
  have hE0 : 0 ≤ E := add_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (mul_nonneg (sq_nonneg t) (integral_nonneg fun _ => sq_nonneg _))
  have hA0 : 0 ≤ A := by dsimp only [A]; positivity
  have hB0 : 0 ≤ B := by dsimp only [B]; positivity
  have hbound : ∀ lam : ℝ, 0 < lam → |Jval K ψ| ≤ (lam / 2) * A + (1 / (2 * lam)) * B := by
    intro lam hlam
    have hen : ENNReal.ofReal |Jval K ψ| ≤ ENNReal.ofReal ((lam / 2) * A + (1 / (2 * lam)) * B) := by
      calc ENNReal.ofReal |Jval K ψ|
          = ‖Jval K ψ‖ₑ := (Real.enorm_eq_ofReal_abs _).symm
        _ ≤ ∫⁻ θ in Ioc (0 : ℝ) π, ‖∫ ξ : ℝ, Jinner K ψ θ ξ‖ₑ := enorm_integral_le_lintegral_enorm _
        _ ≤ ∫⁻ θ in Ioc (0 : ℝ) π, ∫⁻ ξ : ℝ, ‖Jinner K ψ θ ξ‖ₑ :=
            lintegral_mono fun θ => enorm_integral_le_lintegral_enorm _
        _ = ∫⁻ θ in Ioc (0 : ℝ) π, ∫⁻ ξ : ℝ, ENNReal.ofReal |Jinner K ψ θ ξ| := by
            congr 1; ext θ; congr 1; ext ξ; exact Real.enorm_eq_ofReal_abs _
        _ ≤ ENNReal.ofReal ((lam / 2) * A + (1 / (2 * lam)) * B) :=
            lintegral_Jinner_le_amgm hK hψ_cd hψ_cpt hψ0 ht hlam
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hen
  have hsq : Jval K ψ ^ 2 ≤ A * B := by
    by_cases hJ : Jval K ψ = 0
    · rw [hJ, zero_pow (by decide : 2 ≠ 0)]; exact mul_nonneg hA0 hB0
    · have hJp : 0 < |Jval K ψ| := abs_pos.mpr hJ
      by_cases hA : A = 0
      · exfalso
        have h := hbound ((B + 1) / |Jval K ψ|) (div_pos (by linarith) hJp)
        rw [hA, mul_zero, zero_add] at h
        have h1 : 1 / (2 * ((B + 1) / |Jval K ψ|)) * B = B * |Jval K ψ| / (2 * (B + 1)) := by
          field_simp [hJp.ne', (show (0 : ℝ) < B + 1 by linarith).ne']
        rw [h1, le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (B + 1))] at h
        nlinarith
      · have hAp : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
        have h := hbound (|Jval K ψ| / A) (div_pos hJp hAp)
        have h2 : 2 * (|Jval K ψ| / A) * |Jval K ψ| ≤
            2 * (|Jval K ψ| / A) * ((|Jval K ψ| / A / 2) * A + (1 / (2 * (|Jval K ψ| / A))) * B) :=
          mul_le_mul_of_nonneg_left h (by positivity)
        have hsimp : 2 * (|Jval K ψ| / A) * ((|Jval K ψ| / A / 2) * A + (1 / (2 * (|Jval K ψ| / A))) * B) =
            |Jval K ψ| ^ 2 / A + B := by
          field_simp [hAp.ne', hJp.ne']
        rw [hsimp] at h2
        have h3 : |Jval K ψ| ^ 2 / A ≤ B := by
          have : 2 * (|Jval K ψ| / A) * |Jval K ψ| = 2 * (|Jval K ψ| ^ 2 / A) := by ring
          linarith
        rw [div_le_iff₀ hAp, sq_abs] at h3
        linarith
  have hAB : 2 * t * (A * B) = 5 * (4 * π) ^ 2 * (volume.real K) ^ 2 * E := by
    dsimp only [A, B]
    field_simp [Real.pi_ne_zero, ht.ne']
  nlinarith

/-! ### Section 6: Smooth Cutoff Approximation and Proof of OMA.solution -/

private def cutBump (u : ℝ) : ℝ :=
  if |u| ≤ 1 then 1
  else if |u| ≤ 2 then (2 - |u|) ^ 2 * (2 * |u| - 1)
  else 0

private def cutBumpDeriv (u : ℝ) : ℝ :=
  if |u| ≤ 1 then 0
  else if |u| ≤ 2 then
    if 0 ≤ u then 6 * (2 - u) * (1 - u) else -6 * (2 + u) * (1 + u)
  else 0

private lemma cutBump_even (u : ℝ) : cutBump (-u) = cutBump u := by
  unfold cutBump; simp

private lemma cutBump_of_le_one {u : ℝ} (hu : |u| ≤ 1) : cutBump u = 1 := by
  unfold cutBump; simp [hu]

private lemma cutBump_of_ge_two {u : ℝ} (hu : 2 ≤ |u|) : cutBump u = 0 := by
  unfold cutBump
  by_cases h1 : |u| ≤ 1
  · linarith
  · by_cases h2 : |u| ≤ 2
    · have heq : |u| = 2 := le_antisymm h2 hu
      simp [heq]
    · simp [h1, h2]

private lemma cutBump_bounds (u : ℝ) : 0 ≤ cutBump u ∧ cutBump u ≤ 1 := by
  unfold cutBump
  by_cases h1 : |u| ≤ 1
  · simp [h1]
  · push Not at h1
    by_cases h2 : |u| ≤ 2
    · simp only [show ¬|u| ≤ 1 by linarith, ↓reduceIte, h2]
      constructor
      · exact mul_nonneg (sq_nonneg _) (by linarith)
      · have hid : 1 - (2 - |u|) ^ 2 * (2 * |u| - 1) = (|u| - 1) ^ 2 * (5 - 2 * |u|) := by ring
        have hnn : 0 ≤ (|u| - 1) ^ 2 * (5 - 2 * |u|) := mul_nonneg (sq_nonneg _) (by linarith)
        linarith
    · simp [show ¬|u| ≤ 1 by linarith, h2]

private lemma cutBumpDeriv_bounds (u : ℝ) : |cutBumpDeriv u| ≤ 2 := by
  unfold cutBumpDeriv
  by_cases h1 : |u| ≤ 1
  · simp [h1]
  · push Not at h1
    by_cases h2 : |u| ≤ 2
    · simp only [show ¬|u| ≤ 1 by linarith, ↓reduceIte, h2]
      split_ifs with h0
      · have hu1 : 1 < u := by rwa [abs_of_nonneg h0] at h1
        have hu2 : u ≤ 2 := by rwa [abs_of_nonneg h0] at h2
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (2 * u - 3)]
      · push Not at h0
        have hu1 : 1 < -u := by rwa [abs_of_neg h0] at h1
        have hu2 : -u ≤ 2 := by rwa [abs_of_neg h0] at h2
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (2 * u + 3)]
    · simp [show ¬|u| ≤ 1 by linarith, h2]

private lemma cutBumpDeriv_of_le_one {u : ℝ} (hu : |u| ≤ 1) : cutBumpDeriv u = 0 := by
  unfold cutBumpDeriv; simp [hu]

private lemma hasDerivAt_cutBump_nonneg {u : ℝ} (hu0 : 0 ≤ u) :
    HasDerivAt cutBump (cutBumpDeriv u) u := by
  rcases lt_trichotomy u 1 with hu1 | rfl | hu1
  · have hev : cutBump =ᶠ[𝓝 u] fun _ => (1 : ℝ) := by
      filter_upwards [Ioo_mem_nhds (by linarith : (-1 : ℝ) < u) hu1] with x hx
      exact cutBump_of_le_one (abs_le.mpr ⟨hx.1.le, hx.2.le⟩)
    have hval : cutBumpDeriv u = 0 := cutBumpDeriv_of_le_one (by rw [abs_of_nonneg hu0]; linarith)
    rw [hval]
    exact (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq hev
  · rw [cutBumpDeriv_of_le_one (by norm_num)]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm' (a := fun t : ℝ => 5 * |t|) ?_ ?_
    · filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1) |>
        Filter.mem_inf_of_left] with t ht
      change ‖t⁻¹ • (cutBump (1 + t) - cutBump 1)‖ ≤ 5 * |t|
      have hc1 : cutBump 1 = 1 := cutBump_of_le_one (by norm_num)
      rw [hc1, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
      by_cases ht0 : t ≤ 0
      · have hab : |1 + t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith⟩
        rw [cutBump_of_le_one hab, sub_self, abs_zero, mul_zero]; positivity
      · push Not at ht0
        have hgt : ¬|1 + t| ≤ 1 := by rw [abs_of_pos (by linarith)]; linarith
        have hle : |1 + t| ≤ 2 := by rw [abs_of_pos (by linarith)]; linarith [ht.2]
        have hcut : cutBump (1 + t) = (1 - t) ^ 2 * (1 + 2 * t) := by
          unfold cutBump
          rw [if_neg hgt, if_pos hle, abs_of_pos (by linarith : 0 < 1 + t)]
          ring
        rw [hcut, show (1 - t) ^ 2 * (1 + 2 * t) - 1 = t ^ 2 * (2 * t - 3) by ring,
            abs_mul, abs_pow, sq, ← mul_assoc, ← mul_assoc |t|⁻¹,
            inv_mul_cancel₀ (abs_pos.mpr ht0.ne').ne', one_mul]
        have hbd : |2 * t - 3| ≤ 5 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        nlinarith [abs_nonneg t]
    · have h0 : Tendsto (fun t : ℝ => 5 * |t|) (𝓝 0) (𝓝 (5 * |(0 : ℝ)|)) :=
        ((continuous_const.mul continuous_abs).continuousAt).tendsto
      simp only [abs_zero, mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
  · rcases lt_trichotomy u 2 with hu2 | rfl | hu2
    · have hev : cutBump =ᶠ[𝓝 u] fun x => (2 - x) ^ 2 * (2 * x - 1) := by
        filter_upwards [Ioo_mem_nhds hu1 hu2] with x hx
        have hpos : 0 < x := by linarith [hx.1]
        have hgt : ¬|x| ≤ 1 := by rw [abs_of_pos hpos]; linarith [hx.1]
        have hle : |x| ≤ 2 := by rw [abs_of_pos hpos]; linarith [hx.2]
        unfold cutBump
        rw [if_neg hgt, if_pos hle, abs_of_pos hpos]
      have hval : cutBumpDeriv u = 6 * (2 - u) * (1 - u) := by
        unfold cutBumpDeriv
        have hgt : ¬|u| ≤ 1 := by rw [abs_of_nonneg hu0]; linarith
        have hle : |u| ≤ 2 := by rw [abs_of_nonneg hu0]; linarith
        simp [hgt, hle, hu0]
      rw [hval]
      have hd1 : HasDerivAt (fun x : ℝ => (2 - x) ^ 2) (2 * (2 - u) * (-1)) u := by
        have h := ((hasDerivAt_const u (2 : ℝ)).sub (hasDerivAt_id u)).pow 2
        exact h.congr_deriv (by dsimp; ring)
      have hd2 : HasDerivAt (fun x : ℝ => 2 * x - 1) 2 u := by
        have h := ((hasDerivAt_id u).const_mul 2).sub (hasDerivAt_const u 1)
        exact h.congr_deriv (by ring)
      exact ((hd1.mul hd2).congr_deriv (by ring)).congr_of_eventuallyEq hev
    · have hval : cutBumpDeriv 2 = 0 := by
        unfold cutBumpDeriv; norm_num
      rw [hval, hasDerivAt_iff_tendsto_slope_zero]
      refine squeeze_zero_norm' (a := fun t : ℝ => 5 * |t|) ?_ ?_
      · filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1) |>
          Filter.mem_inf_of_left] with t ht
        change ‖t⁻¹ • (cutBump (2 + t) - cutBump 2)‖ ≤ 5 * |t|
        have hc2 : cutBump 2 = 0 := cutBump_of_ge_two (by norm_num)
        rw [hc2, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
        by_cases ht0 : 0 ≤ t
        · have hab : 2 ≤ |2 + t| := by rw [abs_of_nonneg (by linarith)]; linarith
          rw [cutBump_of_ge_two hab, abs_zero, mul_zero]; positivity
        · push Not at ht0
          have hpos : 0 < 2 + t := by linarith [ht.1]
          have hgt : ¬|2 + t| ≤ 1 := by rw [abs_of_pos hpos]; linarith [ht.1]
          have hle : |2 + t| ≤ 2 := by rw [abs_of_pos hpos]; linarith
          have hcut : cutBump (2 + t) = t ^ 2 * (3 + 2 * t) := by
            unfold cutBump
            rw [if_neg hgt, if_pos hle, abs_of_pos hpos]
            ring
          rw [hcut, abs_mul, abs_pow, sq, ← mul_assoc, ← mul_assoc |t|⁻¹,
              inv_mul_cancel₀ (abs_pos.mpr ht0.ne).ne', one_mul]
          have hbd : |3 + 2 * t| ≤ 5 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
          nlinarith [abs_nonneg t]
      · have h0 : Tendsto (fun t : ℝ => 5 * |t|) (𝓝 0) (𝓝 (5 * |(0 : ℝ)|)) :=
          ((continuous_const.mul continuous_abs).continuousAt).tendsto
        simp only [abs_zero, mul_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
    · have hev : cutBump =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hu2] with x hx
        have hx2 : 2 < x := mem_Ioi.mp hx
        exact cutBump_of_ge_two (by rw [abs_of_pos (by linarith)]; linarith)
      have hval : cutBumpDeriv u = 0 := by
        unfold cutBumpDeriv
        have hgt1 : ¬|u| ≤ 1 := by rw [abs_of_nonneg hu0]; linarith
        have hgt2 : ¬|u| ≤ 2 := by rw [abs_of_nonneg hu0]; linarith
        simp [hgt1, hgt2]
      rw [hval]
      exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev

private lemma hasDerivAt_cutBump (u : ℝ) : HasDerivAt cutBump (cutBumpDeriv u) u := by
  by_cases hu0 : 0 ≤ u
  · exact hasDerivAt_cutBump_nonneg hu0
  · push Not at hu0
    have hpos := hasDerivAt_cutBump_nonneg (u := -u) (by linarith)
    have hcomp := hpos.comp u (hasDerivAt_neg u)
    have heq : (cutBump ∘ fun x => -x) = cutBump := by ext x; exact cutBump_even x
    rw [heq] at hcomp
    refine hcomp.congr_deriv ?_
    unfold cutBumpDeriv
    have hneg : ¬(0 : ℝ) ≤ u := not_le.mpr hu0
    have hpos_neg : (0 : ℝ) ≤ -u := by linarith
    simp only [abs_neg, hneg, hpos_neg, ↓reduceIte]
    split_ifs <;> ring

private lemma continuous_cutBumpDeriv : Continuous cutBumpDeriv := by
  have heq : cutBumpDeriv = fun u : ℝ =>
      (u / max 1 |u|) * (6 * (2 - max 1 (min 2 |u|)) * (1 - max 1 (min 2 |u|))) := by
    ext u
    unfold cutBumpDeriv
    by_cases h1 : |u| ≤ 1
    · simp [h1, min_eq_right (by linarith : |u| ≤ 2)]
    · push Not at h1
      by_cases h2 : |u| ≤ 2
      · have hm : max 1 (min 2 |u|) = |u| := by
          rw [min_eq_right h2, max_eq_right h1.le]
        have hden : max 1 |u| = |u| := max_eq_right h1.le
        simp only [show ¬|u| ≤ 1 by linarith, ↓reduceIte, h2, hm, hden]
        by_cases h0 : 0 ≤ u
        · have hab : |u| = u := abs_of_nonneg h0
          have hu_ne : u ≠ 0 := by linarith
          simp only [h0, ↓reduceIte, hab, div_self hu_ne, one_mul]
        · push Not at h0
          have hab : |u| = -u := abs_of_neg h0
          have hu_ne : u ≠ 0 := h0.ne
          simp only [show ¬0 ≤ u by linarith, ↓reduceIte, hab, div_neg, div_self hu_ne]
          ring
      · push Not at h2
        have hm : max 1 (min 2 |u|) = 2 := by
          rw [min_eq_left h2.le, max_eq_right (by norm_num)]
        simp [show ¬|u| ≤ 1 by linarith, show ¬|u| ≤ 2 by linarith, hm]
  rw [heq]
  have hden_ne : ∀ u : ℝ, max (1 : ℝ) |u| ≠ 0 := fun u => by
    have : (1 : ℝ) ≤ max 1 |u| := le_max_left _ _
    linarith
  exact (continuous_id.div (continuous_const.max continuous_abs) hden_ne).mul
    ((continuous_const.mul (continuous_const.sub (continuous_const.max (continuous_const.min continuous_abs)))).mul
      (continuous_const.sub (continuous_const.max (continuous_const.min continuous_abs))))

private lemma contDiff_cutBump : ContDiff ℝ 1 cutBump := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u => (hasDerivAt_cutBump u).differentiableAt, ?_⟩
  have heq : deriv cutBump = cutBumpDeriv := by ext u; exact (hasDerivAt_cutBump u).deriv
  rw [heq]; exact continuous_cutBumpDeriv

private lemma hasCompactSupport_cutBump : HasCompactSupport cutBump := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) ?_
  intro u hu
  rw [Function.mem_support] at hu
  by_contra hnot
  have hgt : 2 ≤ |u| := by
    rw [mem_Icc] at hnot
    by_contra h; push Not at h; exact hnot (abs_le.mp h.le)
  exact hu (cutBump_of_ge_two hgt)

/-- Sobolev L∞ bound: C1 functions vanishing at 0 with φ, φ' ∈ L2 are globally bounded. -/
private lemma exists_bound_of_sobolev {φ : ℝ → ℝ} (hφ_cd : ContDiff ℝ 1 φ) (hφ0 : φ 0 = 0)
    (hφ_int : Integrable (fun x => φ x ^ 2) volume)
    (hφ'_int : Integrable (fun x => deriv φ x ^ 2) volume) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, |φ x| ≤ B := by
  have hsum_int : Integrable (fun u : ℝ => φ u ^ 2 + deriv φ u ^ 2) volume := hφ_int.add hφ'_int
  have hsum_nn : 0 ≤ ∫ u : ℝ, (φ u ^ 2 + deriv φ u ^ 2) :=
    integral_nonneg fun u => by positivity
  refine ⟨1 + ∫ u : ℝ, (φ u ^ 2 + deriv φ u ^ 2), by linarith, fun x => ?_⟩
  have hφ_diff : Differentiable ℝ φ := hφ_cd.differentiable one_ne_zero
  have hcont_prod : Continuous (fun u : ℝ => 2 * φ u * deriv φ u) :=
    (continuous_const.mul hφ_cd.continuous).mul (hφ_cd.continuous_deriv le_rfl)
  have hftc : φ x ^ 2 = ∫ u in (0 : ℝ)..x, 2 * φ u * deriv φ u := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u => φ u ^ 2) (f' := fun u => 2 * φ u * deriv φ u) (a := 0) (b := x)
      (fun u _ => ((hφ_diff u).hasDerivAt.pow 2).congr_deriv (by ring))
      (hcont_prod.intervalIntegrable 0 x)
    rw [hφ0, zero_pow (by decide : 2 ≠ 0), sub_zero] at h
    exact h.symm
  have hsq_le : φ x ^ 2 ≤ ∫ u : ℝ, (φ u ^ 2 + deriv φ u ^ 2) := by
    rcases le_total 0 x with hx | hx
    · rw [hftc, intervalIntegral.integral_of_le hx]
      calc ∫ u in Ioc 0 x, 2 * φ u * deriv φ u
          ≤ ∫ u in Ioc 0 x, (φ u ^ 2 + deriv φ u ^ 2) :=
            setIntegral_mono_on (hcont_prod.integrableOn_Ioc) (hsum_int.integrableOn) measurableSet_Ioc
              (fun u _ => by nlinarith [sq_nonneg (φ u - deriv φ u)])
        _ ≤ ∫ u : ℝ, (φ u ^ 2 + deriv φ u ^ 2) :=
            setIntegral_le_integral hsum_int (Filter.Eventually.of_forall fun _ => by positivity)
    · rw [hftc, intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx, ← integral_neg]
      calc ∫ u in Ioc x 0, -(2 * φ u * deriv φ u)
          ≤ ∫ u in Ioc x 0, (φ u ^ 2 + deriv φ u ^ 2) :=
            setIntegral_mono_on (hcont_prod.neg.integrableOn_Ioc) (hsum_int.integrableOn) measurableSet_Ioc
              (fun u _ => by nlinarith [sq_nonneg (φ u + deriv φ u)])
        _ ≤ ∫ u : ℝ, (φ u ^ 2 + deriv φ u ^ 2) :=
            setIntegral_le_integral hsum_int (Filter.Eventually.of_forall fun _ => by positivity)
  have habs_le : |φ x| ≤ 1 + φ x ^ 2 := by
    have hsq : |φ x| ^ 2 = φ x ^ 2 := sq_abs _
    nlinarith [sq_nonneg (1 - |φ x|), abs_nonneg (φ x)]
  linarith

/-- Measurability of (θ, ξ) ↦ Jinner K ψ θ ξ for continuous ψ. -/
private lemma measurable_Jinner {K : Set (ℝ × ℝ)} (hK : IsCompact K) {ψ : ℝ → ℝ}
    (hψ_cont : Continuous ψ) :
    Measurable (fun q : ℝ × ℝ => Jinner K ψ q.1 q.2) := by
  unfold Jinner
  have hrew : (fun q : ℝ × ℝ => ∫ d : ℝ, (4 * π * |q.2| * ψ (d / (4 * π * |q.2|))) * innerCos K q.1 q.2 d) =
      fun q => ∫ d : ℝ, (4 * π * |q.2| * ψ (d / (4 * π * |q.2|))) * (star (wHat K q.1 q.2) * aHat K q.1 q.2 d).re := by
    ext ⟨θ, ξ⟩; congr 1; ext d; rw [innerCos_eq_re_mul hK θ ξ d]
  rw [hrew]
  have hm1 : Measurable (fun r : (ℝ × ℝ) × ℝ => 4 * π * |r.1.2| * ψ (r.2 / (4 * π * |r.1.2|))) := by
    have ha : Measurable (fun r : (ℝ × ℝ) × ℝ => 4 * π * |r.1.2|) :=
      measurable_const.mul (measurable_abs.comp measurable_fst.snd)
    exact ha.mul (hψ_cont.measurable.comp (measurable_snd.div ha))
  have hm2 : Measurable (fun r : (ℝ × ℝ) × ℝ => (star (wHat K r.1.1 r.1.2) * aHat K r.1.1 r.1.2 r.2).re) := by
    have hw : Measurable (fun r : (ℝ × ℝ) × ℝ => star (wHat K r.1.1 r.1.2)) :=
      Complex.continuous_conj.measurable.comp ((measurable_wHat hK).comp measurable_fst)
    have ha : Measurable (fun r : (ℝ × ℝ) × ℝ => aHat K r.1.1 r.1.2 r.2) :=
      measurable_reassoc (measurable_aHat hK)
    exact Complex.continuous_re.measurable.comp (hw.mul ha)
  exact (StronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
    (hm1.mul hm2).stronglyMeasurable).measurable

/-- Pointwise bound on |Jinner K ψ θ ξ| for globally bounded ψ. -/
private lemma Jinner_abs_le {K : Set (ℝ × ℝ)} (hK : IsCompact K) {M : ℝ} (hM : 0 ≤ M)
    (hKM : ∀ x ∈ K, x.1 ^ 2 + x.2 ^ 2 ≤ M ^ 2) {ψ : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hψ_bdd : ∀ x, |ψ x| ≤ B) (θ ξ : ℝ) :
    |Jinner K ψ θ ξ| ≤ 128 * π * B * M ^ 4 * |ξ| := by
  have hwHat_le : ‖wHat K θ ξ‖ ≤ 4 * M ^ 2 := by
    unfold wHat
    rw [Real.fourier_real_eq]
    calc ‖∫ s : ℝ, Real.fourierChar (-(s * ξ)) • (wK K θ s : ℂ)‖
        ≤ ∫ s : ℝ, ‖Real.fourierChar (-(s * ξ)) • (wK K θ s : ℂ)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ s : ℝ, wK K θ s := by
          congr 1; ext s
          rw [Circle.norm_smul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (wK_bounds hK hM hKM θ s).1]
      _ ≤ ∫ s : ℝ, (Icc (-M) M).indicator (fun _ => (2 * M : ℝ)) s := by
          have hw_int : Integrable (fun s => wK K θ s) := by
            have hm : Measurable (fun s => wK K θ s) :=
              (measurable_wK hK).comp (measurable_const.prodMk measurable_id)
            exact (integrable_of_bounded_support hm.aestronglyMeasurable hM
              (fun s hs => (wK_bounds hK hM hKM θ s).2.2 hs)
              (fun s => by rw [Real.norm_eq_abs, abs_of_nonneg (wK_bounds hK hM hKM θ s).1]; exact (wK_bounds hK hM hKM θ s).2.1)).1
          have hind_int : Integrable ((Icc (-M) M).indicator (fun _ => (2 * M : ℝ))) :=
            (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (hs := measure_Icc_lt_top.ne))
          refine integral_mono hw_int hind_int (fun s => ?_)
          by_cases hs : s ∈ Icc (-M) M
          · simp only [Set.indicator_of_mem hs]; exact (wK_bounds hK hM hKM θ s).2.1
          · rw [Set.indicator_of_notMem hs]
            have hgt : M < |s| := by rw [mem_Icc] at hs; by_contra h; push Not at h; exact hs (abs_le.mp h)
            rw [(wK_bounds hK hM hKM θ s).2.2 hgt]
      _ = 4 * M ^ 2 := by
          rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul,
              Real.volume_real_Icc_of_le (by linarith)]; ring
  have hinner_le : ∀ d : ℝ, |innerCos K θ ξ d| ≤ 8 * M ^ 3 ∧ (2 * M < |d| → innerCos K θ ξ d = 0) := by
    intro d
    rw [innerCos_eq_re_mul hK θ ξ d]
    obtain ⟨ha_le, ha0⟩ := aHat_bounds hK hM hKM θ ξ d
    constructor
    · calc |(star (wHat K θ ξ) * aHat K θ ξ d).re|
          ≤ ‖star (wHat K θ ξ) * aHat K θ ξ d‖ := Complex.abs_re_le_norm _
        _ = ‖wHat K θ ξ‖ * ‖aHat K θ ξ d‖ := by rw [norm_mul, norm_star]
        _ ≤ (4 * M ^ 2) * (2 * M) := mul_le_mul hwHat_le ha_le (norm_nonneg _) (by positivity)
        _ = 8 * M ^ 3 := by ring
    · intro hd; rw [ha0 hd, mul_zero, Complex.zero_re]
  unfold Jinner
  have hnorm_le : ∀ d : ℝ, ‖(4 * π * |ξ| * ψ (d / (4 * π * |ξ|))) * innerCos K θ ξ d‖ ≤
      (Icc (-(2 * M)) (2 * M)).indicator (fun _ => 32 * π * B * M ^ 3 * |ξ|) d := by
    intro d
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * π * |ξ|)]
    by_cases hd : d ∈ Icc (-(2 * M)) (2 * M)
    · simp only [Set.indicator_of_mem hd]
      have h1 : 4 * π * |ξ| * |ψ (d / (4 * π * |ξ|))| ≤ 4 * π * |ξ| * B :=
        mul_le_mul_of_nonneg_left (hψ_bdd _) (by positivity)
      have h2 := (hinner_le d).1
      calc 4 * π * |ξ| * |ψ (d / (4 * π * |ξ|))| * |innerCos K θ ξ d|
          ≤ (4 * π * |ξ| * B) * (8 * M ^ 3) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = 32 * π * B * M ^ 3 * |ξ| := by ring
    · rw [Set.indicator_of_notMem hd]
      have hgt : 2 * M < |d| := by
        rw [mem_Icc] at hd; by_contra h; push Not at h; exact hd (abs_le.mp h)
      rw [(hinner_le d).2 hgt, abs_zero, mul_zero]
  have hind_int : Integrable ((Icc (-(2 * M)) (2 * M)).indicator (fun _ => 32 * π * B * M ^ 3 * |ξ|)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (hs := measure_Icc_lt_top.ne))
  calc |∫ d : ℝ, (4 * π * |ξ| * ψ (d / (4 * π * |ξ|))) * innerCos K θ ξ d|
      = ‖∫ d : ℝ, (4 * π * |ξ| * ψ (d / (4 * π * |ξ|))) * innerCos K θ ξ d‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ d : ℝ, ‖(4 * π * |ξ| * ψ (d / (4 * π * |ξ|))) * innerCos K θ ξ d‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ d : ℝ, (Icc (-(2 * M)) (2 * M)).indicator (fun _ => 32 * π * B * M ^ 3 * |ξ|) d := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          hind_int (Filter.Eventually.of_forall hnorm_le)
    _ = 128 * π * B * M ^ 4 * |ξ| := by
        rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul,
            Real.volume_real_Icc_of_le (by linarith)]; ring

/-- Main theorem: H3 holds for all compact K and C1 H1 even functions vanishing at 0. -/
private lemma H3_main : OMA.R_mo_218508_R3.H3 := by
  intro K hK
  dsimp only
  intro φ hφ_cd hφ0 _hφ_even hφ_int hφ'_int t ht
  change 2 * t * Jval K φ ^ 2 ≤ 5 * (4 * π) ^ 2 * (volume.real K) ^ 2 *
    ((∫ x : ℝ, φ x ^ 2) + t ^ 2 * (∫ x : ℝ, deriv φ x ^ 2))
  obtain ⟨M, hM, hKM⟩ := exists_radius_of_isCompact hK
  have hM0 : 0 ≤ M := by linarith
  obtain ⟨B, hB0, hφ_bdd⟩ := exists_bound_of_sobolev hφ_cd hφ0 hφ_int hφ'_int
  have hφ_cont : Continuous φ := hφ_cd.continuous
  have hφ_diff : Differentiable ℝ φ := hφ_cd.differentiable one_ne_zero
  have hφ'_cont : Continuous (deriv φ) := hφ_cd.continuous_deriv le_rfl
  -- Define compactly supported C1 approximations φn n x = cutBump (x / (n + 1)) * φ x
  let R : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hR_pos : ∀ n : ℕ, 0 < R n := fun n => by dsimp only [R]; positivity
  have hR_ge1 : ∀ n : ℕ, 1 ≤ R n := fun n => by dsimp only [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
  let φn : ℕ → ℝ → ℝ := fun n x => cutBump (x / R n) * φ x
  have hφn_cd : ∀ n : ℕ, ContDiff ℝ 1 (φn n) := fun n =>
    (contDiff_cutBump.comp (contDiff_id.div_const (R n))).mul hφ_cd
  have hφn_cpt : ∀ n : ℕ, HasCompactSupport (φn n) := by
    intro n
    have hcomp : HasCompactSupport (fun x : ℝ => cutBump (x / R n)) := by
      have heq : (fun x : ℝ => cutBump (x / R n)) = fun x => cutBump ((R n)⁻¹ * x) := by
        ext x; rw [div_eq_inv_mul]
      rw [heq]
      exact hasCompactSupport_cutBump.comp_homeomorph (Homeomorph.mulLeft₀ (R n)⁻¹ (inv_ne_zero (hR_pos n).ne'))
    exact hcomp.mul_right
  have hφn0 : ∀ n : ℕ, φn n 0 = 0 := fun n => by simp [φn, hφ0]
  have hφn_bdd : ∀ n x, |φn n x| ≤ B := by
    intro n x
    dsimp only [φn]
    rw [abs_mul, abs_of_nonneg (cutBump_bounds _).1]
    calc cutBump (x / R n) * |φ x| ≤ 1 * B :=
          mul_le_mul (cutBump_bounds _).2 (hφ_bdd x) (abs_nonneg _) zero_le_one
      _ = B := one_mul B
  -- Derivative formula for φn n
  have hφn_deriv : ∀ n x, deriv (φn n) x =
      (cutBumpDeriv (x / R n) / R n) * φ x + cutBump (x / R n) * deriv φ x := by
    intro n x
    have h1 : HasDerivAt (fun y : ℝ => cutBump (y / R n)) (cutBumpDeriv (x / R n) / R n) x := by
      have hc := (hasDerivAt_cutBump (x / R n)).comp x ((hasDerivAt_id x).div_const (R n))
      exact hc.congr_deriv (by ring)
    exact (h1.mul (hφ_diff x).hasDerivAt).deriv
  -- Inequality holds for every φn n
  have hH3_n : ∀ n : ℕ, 2 * t * Jval K (φn n) ^ 2 ≤
      5 * (4 * π) ^ 2 * (volume.real K) ^ 2 *
        ((∫ x : ℝ, φn n x ^ 2) + t ^ 2 * (∫ x : ℝ, deriv (φn n) x ^ 2)) :=
    fun n => H3_of_compactSupport hK (hφn_cd n) (hφn_cpt n) (hφn0 n) ht
  -- RHS convergence: ∫ (φn n)^2 → ∫ φ^2 and ∫ (deriv (φn n))^2 → ∫ (deriv φ)^2
  have htend_L2 : Tendsto (fun n : ℕ => ∫ x : ℝ, φn n x ^ 2) atTop (𝓝 (∫ x : ℝ, φ x ^ 2)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun x => φ x ^ 2)
      (fun n => ((hφn_cd n).continuous.pow 2).aestronglyMeasurable) hφ_int ?_ ?_
    · intro n; filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      dsimp only [φn]
      rw [mul_pow]
      have hcb : cutBump (x / R n) ^ 2 ≤ 1 := by
        have hb := cutBump_bounds (x / R n); nlinarith
      nlinarith [sq_nonneg (φ x)]
    · filter_upwards with x
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt |x|
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have hRn : |x| ≤ R n := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        dsimp only [R]; linarith
      have hab : |x / R n| ≤ 1 := by
        rw [abs_div, abs_of_pos (hR_pos n), div_le_one (hR_pos n)]; exact hRn
      simp [φn, cutBump_of_le_one hab]
  have htend_H1 : Tendsto (fun n : ℕ => ∫ x : ℝ, deriv (φn n) x ^ 2) atTop
      (𝓝 (∫ x : ℝ, deriv φ x ^ 2)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun x => 8 * φ x ^ 2 + 2 * deriv φ x ^ 2)
      (fun n => (((hφn_cd n).continuous_deriv le_rfl).pow 2).aestronglyMeasurable)
      ((hφ_int.const_mul 8).add (hφ'_int.const_mul 2)) ?_ ?_
    · intro n; filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hφn_deriv n x]
      have h1 : (cutBumpDeriv (x / R n) / R n) ^ 2 ≤ 4 := by
        have hd : |cutBumpDeriv (x / R n)| ≤ 2 := cutBumpDeriv_bounds _
        have hd2 : cutBumpDeriv (x / R n) ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith [abs_nonneg (cutBumpDeriv (x / R n))]
        have hR1 : 1 ≤ R n ^ 2 := by nlinarith [hR_ge1 n]
        rw [div_pow, div_le_iff₀ (by positivity)]
        nlinarith
      have h2 : cutBump (x / R n) ^ 2 ≤ 1 := by
        have hb := cutBump_bounds (x / R n); nlinarith
      have hab : ((cutBumpDeriv (x / R n) / R n) * φ x + cutBump (x / R n) * deriv φ x) ^ 2 ≤
          2 * ((cutBumpDeriv (x / R n) / R n) * φ x) ^ 2 + 2 * (cutBump (x / R n) * deriv φ x) ^ 2 := by
        nlinarith [sq_nonneg ((cutBumpDeriv (x / R n) / R n) * φ x - cutBump (x / R n) * deriv φ x)]
      rw [mul_pow, mul_pow] at hab
      nlinarith [sq_nonneg (φ x), sq_nonneg (deriv φ x)]
    · filter_upwards with x
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt |x|
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have hRn : |x| ≤ R n := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        dsimp only [R]; linarith
      have hab : |x / R n| ≤ 1 := by
        rw [abs_div, abs_of_pos (hR_pos n), div_le_one (hR_pos n)]; exact hRn
      rw [hφn_deriv n x, cutBump_of_le_one hab, cutBumpDeriv_of_le_one hab]
      simp
  -- LHS convergence: Jval K (φn n) → Jval K φ
  let cn : ℕ → ℝ := fun n => 2 * M / (4 * π * R n)
  have hcn_pos : ∀ n, 0 < cn n := fun n => by dsimp only [cn]; positivity
  have hJinner_eq_outer : ∀ (n : ℕ) (θ ξ : ℝ), cn n ≤ |ξ| → Jinner K (φn n) θ ξ = Jinner K φ θ ξ := by
    intro n θ ξ hξ
    unfold Jinner
    congr 1; ext d
    by_cases hd : 2 * M < |d|
    · have h0 : innerCos K θ ξ d = 0 := by
        rw [innerCos_eq_re_mul hK θ ξ d, (aHat_bounds hK hM0 hKM θ ξ d).2 hd, mul_zero, Complex.zero_re]
      rw [h0, mul_zero, mul_zero]
    · push Not at hd
      have hα_pos : 0 < 4 * π * |ξ| := by
        have : 0 < |ξ| := lt_of_lt_of_le (hcn_pos n) hξ
        positivity
      have harg : |d / (4 * π * |ξ|) / R n| ≤ 1 := by
        rw [abs_div, abs_div, abs_of_pos hα_pos, abs_of_pos (hR_pos n), div_div,
            div_le_one (mul_pos hα_pos (hR_pos n))]
        have hle2 : 2 * M ≤ 4 * π * |ξ| * R n := by
          have h1 := (div_le_iff₀ (by positivity : 0 < 4 * π * R n)).mp hξ
          linarith
        linarith
      simp only [φn, cutBump_of_le_one harg, one_mul]
  have hJinner_diff_le : ∀ (n : ℕ) (θ ξ : ℝ),
      |Jinner K (φn n) θ ξ - Jinner K φ θ ξ| ≤
        (Icc (-cn n) (cn n)).indicator (fun _ => 256 * π * B * M ^ 4 * cn n) ξ := by
    intro n θ ξ
    by_cases hξ : cn n ≤ |ξ|
    · rw [hJinner_eq_outer n θ ξ hξ, sub_self, abs_zero]
      by_cases hm : ξ ∈ Icc (-cn n) (cn n)
      · simp only [Set.indicator_of_mem hm]; positivity
      · rw [Set.indicator_of_notMem hm]
    · push Not at hξ
      have hm : ξ ∈ Icc (-cn n) (cn n) := abs_le.mp hξ.le
      simp only [Set.indicator_of_mem hm]
      have h1 := Jinner_abs_le hK hM0 hKM hB0 (hφn_bdd n) θ ξ
      have h2 := Jinner_abs_le hK hM0 hKM hB0 hφ_bdd θ ξ
      calc |Jinner K (φn n) θ ξ - Jinner K φ θ ξ|
          ≤ |Jinner K (φn n) θ ξ| + |Jinner K φ θ ξ| := abs_sub _ _
        _ ≤ 128 * π * B * M ^ 4 * |ξ| + 128 * π * B * M ^ 4 * |ξ| := add_le_add h1 h2
        _ ≤ 256 * π * B * M ^ 4 * cn n := by
            have hc_nn : 0 ≤ 256 * π * B * M ^ 4 := by positivity
            nlinarith
  -- Finite lintegral of |Jinner K (φn n)| and |Jinner K φ| on Ioc 0 π × ℝ
  have hlt_φn : ∀ n : ℕ, (∫⁻ θ in Ioc (0 : ℝ) π, ∫⁻ ξ : ℝ, ‖Jinner K (φn n) θ ξ‖ₑ) < ⊤ := by
    intro n
    have h := lintegral_Jinner_le_amgm hK (hφn_cd n) (hφn_cpt n) (hφn0 n) zero_lt_one zero_lt_one
    have heq : (∫⁻ θ in Ioc (0 : ℝ) π, ∫⁻ ξ : ℝ, ‖Jinner K (φn n) θ ξ‖ₑ) =
        ∫⁻ θ in Ioc (0 : ℝ) π, ∫⁻ ξ : ℝ, ENNReal.ofReal |Jinner K (φn n) θ ξ| := by
      congr 1; ext θ; congr 1; ext ξ; exact Real.enorm_eq_ofReal_abs _
    rw [heq]
    exact lt_of_le_of_lt h ENNReal.ofReal_lt_top
  have hlt_φ : (∫⁻ θ in Ioc (0 : ℝ) π, ∫⁻ ξ : ℝ, ‖Jinner K φ θ ξ‖ₑ) < ⊤ := by
    have htri : ∀ θ ξ : ℝ, ‖Jinner K φ θ ξ‖ₑ ≤
        ‖Jinner K (φn 0) θ ξ‖ₑ + ENNReal.ofReal ((Icc (-cn 0) (cn 0)).indicator (fun _ => 256 * π * B * M ^ 4 * cn 0) ξ) := by
      intro θ ξ
      rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs,
          ← ENNReal.ofReal_add (abs_nonneg _) (Set.indicator_nonneg (fun _ _ => by positivity) _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hd := hJinner_diff_le 0 θ ξ
      have hsub : |Jinner K φ θ ξ| ≤ |Jinner K (φn 0) θ ξ| + |Jinner K (φn 0) θ ξ - Jinner K φ θ ξ| := by
        calc |Jinner K φ θ ξ| = |Jinner K (φn 0) θ ξ - (Jinner K (φn 0) θ ξ - Jinner K φ θ ξ)| := by ring_nf
          _ ≤ |Jinner K (φn 0) θ ξ| + |Jinner K (φn 0) θ ξ - Jinner K φ θ ξ| := abs_sub _ _
      linarith
    have hbox_int : Integrable ((Icc (-cn 0) (cn 0)).indicator (fun _ => 256 * π * B * M ^ 4 * cn 0)) volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (hs := measure_Icc_lt_top.ne))
    have hbox_lt : (∫⁻ ξ : ℝ, ENNReal.ofReal ((Icc (-cn 0) (cn 0)).indicator (fun _ => 256 * π * B * M ^ 4 * cn 0) ξ)) < ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hbox_int
          (Filter.Eventually.of_forall fun _ => Set.indicator_nonneg (fun _ _ => by positivity) _)]
      exact ENNReal.ofReal_lt_top
    have hm0 : Measurable (fun p : ℝ × ℝ => ‖Jinner K (φn 0) p.1 p.2‖ₑ) :=
      (measurable_Jinner hK (hφn_cd 0).continuous).enorm
    have hle_sum : (∫⁻ θ in Ioc (0 : ℝ) π, ∫⁻ ξ : ℝ, ‖Jinner K φ θ ξ‖ₑ) ≤
        (∫⁻ θ in Ioc (0 : ℝ) π, ∫⁻ ξ : ℝ, ‖Jinner K (φn 0) θ ξ‖ₑ) +
          (∫⁻ _θ in Ioc (0 : ℝ) π, ∫⁻ ξ : ℝ, ENNReal.ofReal ((Icc (-cn 0) (cn 0)).indicator (fun _ => 256 * π * B * M ^ 4 * cn 0) ξ)) := by
      calc _ ≤ ∫⁻ θ in Ioc (0 : ℝ) π,
                ((∫⁻ ξ : ℝ, ‖Jinner K (φn 0) θ ξ‖ₑ) +
                  ∫⁻ ξ : ℝ, ENNReal.ofReal ((Icc (-cn 0) (cn 0)).indicator (fun _ => 256 * π * B * M ^ 4 * cn 0) ξ)) := by
              refine lintegral_mono fun θ => ?_
              calc _ ≤ ∫⁻ ξ : ℝ, (‖Jinner K (φn 0) θ ξ‖ₑ +
                        ENNReal.ofReal ((Icc (-cn 0) (cn 0)).indicator (fun _ => 256 * π * B * M ^ 4 * cn 0) ξ)) :=
                      lintegral_mono (htri θ)
                _ = _ := lintegral_add_left (hm0.comp (measurable_const.prodMk measurable_id)) _
        _ = _ := lintegral_add_left hm0.lintegral_prod_right' _
    have hconst_lt : (∫⁻ _θ in Ioc (0 : ℝ) π,
        ∫⁻ ξ : ℝ, ENNReal.ofReal ((Icc (-cn 0) (cn 0)).indicator (fun _ => 256 * π * B * M ^ 4 * cn 0) ξ)) < ⊤ := by
      rw [lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top hbox_lt measure_Ioc_lt_top
    exact lt_of_le_of_lt hle_sum (ENNReal.add_lt_top.mpr ⟨hlt_φn 0, hconst_lt⟩)
  -- Jval K (φn n) → Jval K φ with explicit O(cn n ^ 2) bound
  have hJval_diff : ∀ n : ℕ, |Jval K (φn n) - Jval K φ| ≤ 512 * π ^ 2 * B * M ^ 4 * cn n ^ 2 := by
    intro n
    have hm_n : Measurable (fun q : ℝ × ℝ => Jinner K (φn n) q.1 q.2) :=
      measurable_Jinner hK (hφn_cd n).continuous
    have hm_φ : Measurable (fun q : ℝ × ℝ => Jinner K φ q.1 q.2) :=
      measurable_Jinner hK hφ_cont
    have hae_n : ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) π), Integrable (fun ξ => Jinner K (φn n) θ ξ) volume := by
      have hlt_ae := MeasureTheory.ae_lt_top hm_n.enorm.lintegral_prod_right' (hlt_φn n).ne
      filter_upwards [hlt_ae] with θ hθ
      exact ⟨(hm_n.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, hθ⟩
    have hae_φ : ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) π), Integrable (fun ξ => Jinner K φ θ ξ) volume := by
      have hlt_ae := MeasureTheory.ae_lt_top hm_φ.enorm.lintegral_prod_right' hlt_φ.ne
      filter_upwards [hlt_ae] with θ hθ
      exact ⟨(hm_φ.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, hθ⟩
    have hint_θn : IntegrableOn (fun θ : ℝ => ∫ ξ : ℝ, Jinner K (φn n) θ ξ) (Ioc 0 π) := by
      refine ⟨(StronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ)) hm_n.stronglyMeasurable).aestronglyMeasurable, ?_⟩
      exact lt_of_le_of_lt (lintegral_mono fun θ => enorm_integral_le_lintegral_enorm _) (hlt_φn n)
    have hint_θφ : IntegrableOn (fun θ : ℝ => ∫ ξ : ℝ, Jinner K φ θ ξ) (Ioc 0 π) := by
      refine ⟨(StronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ)) hm_φ.stronglyMeasurable).aestronglyMeasurable, ?_⟩
      exact lt_of_le_of_lt (lintegral_mono fun θ => enorm_integral_le_lintegral_enorm _) hlt_φ
    have hae_diff : ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) π),
        ‖(∫ ξ : ℝ, Jinner K (φn n) θ ξ) - (∫ ξ : ℝ, Jinner K φ θ ξ)‖ ≤
          512 * π * B * M ^ 4 * cn n ^ 2 := by
      filter_upwards [hae_n, hae_φ] with θ hθn hθφ
      rw [← integral_sub hθn hθφ]
      have hind_int : Integrable ((Icc (-cn n) (cn n)).indicator (fun _ => 256 * π * B * M ^ 4 * cn n)) volume :=
        (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (hs := measure_Icc_lt_top.ne))
      calc ‖∫ ξ : ℝ, (Jinner K (φn n) θ ξ - Jinner K φ θ ξ)‖
          ≤ ∫ ξ : ℝ, ‖Jinner K (φn n) θ ξ - Jinner K φ θ ξ‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ ξ : ℝ, (Icc (-cn n) (cn n)).indicator (fun _ => 256 * π * B * M ^ 4 * cn n) ξ :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              hind_int (Filter.Eventually.of_forall fun ξ => by
                dsimp only; rw [Real.norm_eq_abs]; exact hJinner_diff_le n θ ξ)
        _ = 512 * π * B * M ^ 4 * cn n ^ 2 := by
            rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul,
                Real.volume_real_Icc_of_le (by linarith [hcn_pos n])]; ring
    unfold Jval
    rw [← integral_sub hint_θn hint_θφ]
    have hconst_int : IntegrableOn (fun _ : ℝ => 512 * π * B * M ^ 4 * cn n ^ 2) (Ioc 0 π) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    calc |∫ θ in Ioc (0 : ℝ) π, ((∫ ξ : ℝ, Jinner K (φn n) θ ξ) - (∫ ξ : ℝ, Jinner K φ θ ξ))|
        = ‖∫ θ in Ioc (0 : ℝ) π, ((∫ ξ : ℝ, Jinner K (φn n) θ ξ) - (∫ ξ : ℝ, Jinner K φ θ ξ))‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ θ in Ioc (0 : ℝ) π, ‖(∫ ξ : ℝ, Jinner K (φn n) θ ξ) - (∫ ξ : ℝ, Jinner K φ θ ξ)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _θ in Ioc (0 : ℝ) π, (512 * π * B * M ^ 4 * cn n ^ 2) :=
          integral_mono_ae (hint_θn.sub hint_θφ).norm hconst_int hae_diff
      _ = 512 * π ^ 2 * B * M ^ 4 * cn n ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le Real.pi_pos.le, sub_zero]; ring
  have htend_cn : Tendsto cn atTop (𝓝 0) := by
    have hR_top : Tendsto R atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
    have hden_top : Tendsto (fun n => 4 * π * R n) atTop atTop :=
      hR_top.const_mul_atTop (by positivity)
    exact tendsto_const_nhds.div_atTop hden_top
  have htend_J : Tendsto (fun n : ℕ => Jval K (φn n)) atTop (𝓝 (Jval K φ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm (a := fun n => 512 * π ^ 2 * B * M ^ 4 * cn n ^ 2)
      (fun n => by rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs]; exact hJval_diff n) ?_
    simpa using (htend_cn.pow 2).const_mul (512 * π ^ 2 * B * M ^ 4)
  -- Pass the inequality hH3_n to the limit n → ∞
  have htend_lhs : Tendsto (fun n : ℕ => 2 * t * Jval K (φn n) ^ 2) atTop
      (𝓝 (2 * t * Jval K φ ^ 2)) :=
    (htend_J.pow 2).const_mul (2 * t)
  have htend_rhs : Tendsto (fun n : ℕ => 5 * (4 * π) ^ 2 * (volume.real K) ^ 2 *
      ((∫ x : ℝ, φn n x ^ 2) + t ^ 2 * (∫ x : ℝ, deriv (φn n) x ^ 2))) atTop
      (𝓝 (5 * (4 * π) ^ 2 * (volume.real K) ^ 2 *
        ((∫ x : ℝ, φ x ^ 2) + t ^ 2 * (∫ x : ℝ, deriv φ x ^ 2)))) :=
    (htend_L2.add (htend_H1.const_mul (t ^ 2))).const_mul _
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs (Filter.Eventually.of_forall hH3_n)

end

end MO218508H3

theorem OMA.solution : OMA.R_mo_218508_R3.H3 := MO218508H3.H3_main
