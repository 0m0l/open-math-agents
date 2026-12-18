import OMAStatements.S_mo_229789

-- Problem: Fourier multipliers analytic in a strip act on weighted L2
-- Upstream: formal-conjectures statements/mo-229789.lean (declaration OMA.S_mo_229789.main)
-- Credit: @LeGenAI
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory Filter Set Complex Real
open scoped ENNReal NNReal Topology FourierTransform ComplexConjugate SchwartzMap InnerProductSpace

noncomputable section

namespace OMA.S_mo_229789_Proof

open OMA.S_mo_229789

-- Section 1: Basic properties of the anisotropic weight and measure

private def weightSq (γMinus γPlus : ℝ) (x : ℝ) : ℝ :=
  Real.rpow (1 + x ^ (2 : ℕ)) (if x < 0 then γMinus else γPlus)

private lemma weightSq_pos (γMinus γPlus x : ℝ) : 0 < weightSq γMinus γPlus x := by
  unfold weightSq
  have h1 : 0 < 1 + x ^ (2 : ℕ) := by positivity
  exact Real.rpow_pos_of_pos h1 _

private lemma measurable_weightSq (γMinus γPlus : ℝ) :
    Measurable (weightSq γMinus γPlus) := by
  unfold weightSq
  have hbase : Measurable (fun x : ℝ => 1 + x ^ (2 : ℕ)) := by fun_prop
  have hexp : Measurable (fun x : ℝ => if x < 0 then γMinus else γPlus) :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const
  exact hbase.pow hexp

private lemma measurable_weightDensity (γMinus γPlus : ℝ) :
    Measurable (fun x : ℝ => ENNReal.ofReal (weightSq γMinus γPlus x)) :=
  ENNReal.measurable_ofReal.comp (measurable_weightSq γMinus γPlus)

private lemma weightedMeasure_eq (γMinus γPlus : ℝ) :
    weightedMeasure γMinus γPlus =
      volume.withDensity (fun x => ENNReal.ofReal (weightSq γMinus γPlus x)) := rfl

private lemma ae_weighted_iff (γMinus γPlus : ℝ) {p : ℝ → Prop} :
    (∀ᵐ x ∂weightedMeasure γMinus γPlus, p x) ↔ (∀ᵐ x ∂volume, p x) := by
  rw [weightedMeasure_eq, ae_withDensity_iff (measurable_weightDensity γMinus γPlus)]
  constructor
  · intro h
    filter_upwards [h] with x hx
    exact hx (ENNReal.ofReal_pos.mpr (weightSq_pos γMinus γPlus x)).ne'
  · intro h
    filter_upwards [h] with x hx _
    exact hx

private lemma aeEq_weighted_iff (γMinus γPlus : ℝ) {α : Type*} {f g : ℝ → α} :
    (f =ᵐ[weightedMeasure γMinus γPlus] g) ↔ (f =ᵐ[volume] g) :=
  ae_weighted_iff γMinus γPlus

private lemma aestronglyMeasurable_weighted_iff (γMinus γPlus : ℝ) {f : ℝ → ℂ} :
    AEStronglyMeasurable f (weightedMeasure γMinus γPlus) ↔
      AEStronglyMeasurable f volume := by
  constructor
  · rintro ⟨g, hg, hfg⟩
    exact ⟨g, hg, (aeEq_weighted_iff γMinus γPlus).mp hfg⟩
  · rintro ⟨g, hg, hfg⟩
    exact ⟨g, hg, (aeEq_weighted_iff γMinus γPlus).mpr hfg⟩

private lemma eLpNorm_two_sq (f : ℝ → ℂ) (μ : Measure ℝ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  rw [← ENNReal.rpow_natCast,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    ← ENNReal.rpow_mul]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simp only [h2, Nat.cast_ofNat, one_div, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0),
    ENNReal.rpow_one]
  congr 1 with x
  exact ENNReal.rpow_natCast ‖f x‖ₑ 2

private lemma ennreal_le_of_sq_le {a b : ℝ≥0∞} (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  have h1 := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_natCast a 2, ← ENNReal.rpow_natCast b 2,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h1
  simpa using h1

private lemma lp_coeFn_finset_sum {ι : Type*} {μ : Measure ℝ} (s : Finset ι) (f : ι → Lp ℂ 2 μ) :
    ((∑ i ∈ s, f i : Lp ℂ 2 μ) : ℝ → ℂ) =ᵐ[μ] fun x => ∑ i ∈ s, (f i : ℝ → ℂ) x := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
    exact hx
  · intro a t ha ih
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ t, f i), ih] with x hadd hih
    simp only [Pi.add_apply] at hadd
    rw [hadd, hih, Finset.sum_insert ha]

private lemma eLpNorm_two_sq_weighted (γMinus γPlus : ℝ) {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm f 2 (weightedMeasure γMinus γPlus) ^ 2 =
      ∫⁻ x, ENNReal.ofReal (weightSq γMinus γPlus x) * ‖f x‖ₑ ^ 2 ∂volume := by
  rw [eLpNorm_two_sq, weightedMeasure_eq]
  have hg : AEMeasurable (fun x => ‖f x‖ₑ ^ 2) volume :=
    hf.enorm.pow_const (2 : ℕ)
  simpa [Pi.mul_apply] using
    lintegral_withDensity_eq_lintegral_mul₀
      (measurable_weightDensity γMinus γPlus).aemeasurable hg

private lemma eLpNorm_two_sq_weighted_restrict (γMinus γPlus : ℝ) {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f volume) {s : Set ℝ} (hs : MeasurableSet s) :
    eLpNorm (s.indicator f) 2 (weightedMeasure γMinus γPlus) ^ 2 =
      ∫⁻ x in s, ENNReal.ofReal (weightSq γMinus γPlus x) * ‖f x‖ₑ ^ 2 ∂volume := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hs, eLpNorm_two_sq, weightedMeasure_eq]
  have hg : AEMeasurable (fun x => ‖f x‖ₑ ^ 2) volume :=
    hf.enorm.pow_const (2 : ℕ)
  simpa [Pi.mul_apply] using
    setLIntegral_withDensity_eq_lintegral_mul₀
      (measurable_weightDensity γMinus γPlus).aemeasurable hg hs

private lemma norm_sq_eq_toReal_eLpNorm_sq {μ : Measure ℝ} (v : Lp ℂ 2 μ) :
    ‖v‖ ^ 2 = (eLpNorm (v : ℝ → ℂ) 2 μ ^ 2).toReal := by
  rw [Lp.norm_def, ← ENNReal.toReal_pow]

-- Section 2: Canonical multiplier operator on unweighted L²

private lemma memLp_mul_of_bdd {g : ℝ → ℂ} (hg : Continuous g) {C : ℝ}
    (hC : ∀ k, ‖g k‖ ≤ C) (f : UnweightedL2) :
    MemLp (fun k => g k * f k) 2 volume := by
  have hC0 : 0 ≤ C := (norm_nonneg (g 0)).trans (hC 0)
  refine MemLp.mono' ((Lp.memLp f).norm.const_mul C)
    (hg.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) ?_
  filter_upwards with k
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _)

private def mulCLM {g : ℝ → ℂ} (hg : Continuous g) {C : ℝ}
    (hC : ∀ k, ‖g k‖ ≤ C) : UnweightedL2 →L[ℂ] UnweightedL2 :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_mul_of_bdd hg hC f).toLp (fun k => g k * f k)
      map_add' := fun f₁ f₂ => by
        apply Lp.ext
        filter_upwards [(memLp_mul_of_bdd hg hC (f₁ + f₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_mul_of_bdd hg hC f₁).toLp _) ((memLp_mul_of_bdd hg hC f₂).toLp _),
          (memLp_mul_of_bdd hg hC f₁).coeFn_toLp,
          (memLp_mul_of_bdd hg hC f₂).coeFn_toLp,
          Lp.coeFn_add f₁ f₂] with k h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5 ⊢
        rw [h1, h2, h3, h4, h5, mul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(memLp_mul_of_bdd hg hC (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_mul_of_bdd hg hC f).toLp _),
          (memLp_mul_of_bdd hg hC f).coeFn_toLp,
          Lp.coeFn_smul c f] with k h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h2 h4 ⊢
        rw [h1, h2, h3, h4]
        ring }
    C
    (fun f => by
      have hC0 : 0 ≤ C := (norm_nonneg (g 0)).trans (hC 0)
      change ‖(memLp_mul_of_bdd hg hC f).toLp (fun k => g k * f k)‖ ≤ C * ‖f‖
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (memLp_mul_of_bdd hg hC f).coeFn_toLp]
      have hle : eLpNorm (fun k => g k * f k) 2 volume ≤ ENNReal.ofReal C * eLpNorm f 2 volume := by
        calc
          eLpNorm (fun k => g k * f k) 2 volume
              ≤ eLpNorm (fun k => C • ‖f k‖) 2 volume := by
                apply eLpNorm_mono_real
                intro k
                rw [norm_mul, smul_eq_mul]
                exact mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _)
          _ = ‖C‖ₑ * eLpNorm (fun k => ‖f k‖) 2 volume := eLpNorm_const_smul C _ 2 volume
          _ = ENNReal.ofReal C * eLpNorm f 2 volume := by
                rw [Real.enorm_eq_ofReal hC0, eLpNorm_norm]
      calc
        (eLpNorm (fun k => g k * f k) 2 volume).toReal
            ≤ (ENNReal.ofReal C * eLpNorm f 2 volume).toReal :=
              ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) hle
        _ = C * (eLpNorm f 2 volume).toReal := by
              rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0])

private lemma coeFn_mulCLM {g : ℝ → ℂ} (hg : Continuous g) {C : ℝ}
    (hC : ∀ k, ‖g k‖ ≤ C) (f : UnweightedL2) :
    ((mulCLM hg hC f : UnweightedL2) : ℝ → ℂ) =ᵐ[volume] fun k => g k * f k :=
  (memLp_mul_of_bdd hg hC f).coeFn_toLp

private def multOp {g : ℝ → ℂ} (hg : Continuous g) {C : ℝ}
    (hC : ∀ k, ‖g k‖ ≤ C) : UnweightedL2 →L[ℂ] UnweightedL2 :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((mulCLM hg hC).comp (Lp.fourierTransformₗᵢ ℝ ℂ).toLinearIsometry.toContinuousLinearMap)

private lemma fourier_multOp_ae {g : ℝ → ℂ} (hg : Continuous g) {C : ℝ}
    (hC : ∀ k, ‖g k‖ ≤ C) (u : UnweightedL2) :
    (((𝓕 (multOp hg hC u) : UnweightedL2) : ℝ → ℂ)) =ᵐ[volume]
      fun k => g k * (𝓕 u : UnweightedL2) k := by
  have hEq : 𝓕 (multOp hg hC u) = mulCLM hg hC (𝓕 u) := by
    change Lp.fourierTransformₗᵢ ℝ ℂ
      ((Lp.fourierTransformₗᵢ ℝ ℂ).symm (mulCLM hg hC (Lp.fourierTransformₗᵢ ℝ ℂ u))) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [hEq]
  exact coeFn_mulCLM hg hC (𝓕 u)

private lemma norm_multOp_le {g : ℝ → ℂ} (hg : Continuous g) {C : ℝ}
    (hC : ∀ k, ‖g k‖ ≤ C) (u : UnweightedL2) :
    ‖multOp hg hC u‖ ≤ C * ‖u‖ := by
  have h1 : ‖multOp hg hC u‖ = ‖mulCLM hg hC (𝓕 u)‖ := by
    change ‖(Lp.fourierTransformₗᵢ ℝ ℂ).symm (mulCLM hg hC (𝓕 u))‖ = _
    exact (Lp.fourierTransformₗᵢ ℝ ℂ).symm.norm_map _
  rw [h1]
  have hC0 : 0 ≤ C := (norm_nonneg (g 0)).trans (hC 0)
  have hop : ‖mulCLM hg hC‖ ≤ C := LinearMap.mkContinuous_norm_le _ hC0 _
  have h2 : ‖mulCLM hg hC (𝓕 u)‖ ≤ C * ‖𝓕 u‖ :=
    ((mulCLM hg hC).le_opNorm (𝓕 u)).trans (mul_le_mul_of_nonneg_right hop (norm_nonneg _))
  simpa only [Lp.norm_fourier_eq] using h2

private lemma multOp_eq_of_fourier_ae {g : ℝ → ℂ} (hg : Continuous g) {C : ℝ}
    (hC : ∀ k, ‖g k‖ ≤ C) {M : UnweightedL2 → UnweightedL2}
    (hM : ∀ u : UnweightedL2,
      (((𝓕 (M u) : UnweightedL2) : ℝ → ℂ)) =ᵐ[volume] fun k => g k * (𝓕 u : UnweightedL2) k)
    (u : UnweightedL2) : M u = multOp hg hC u := by
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  apply Lp.ext
  exact (hM u).trans (fourier_multOp_ae hg hC u).symm

private lemma multOp_comp_inv {g₁ g₂ : ℝ → ℂ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    {C₁ C₂ : ℝ} (hC₁ : ∀ k, ‖g₁ k‖ ≤ C₁) (hC₂ : ∀ k, ‖g₂ k‖ ≤ C₂)
    (hinv : ∀ k, g₁ k * g₂ k = 1) (u : UnweightedL2) :
    multOp hg₁ hC₁ (multOp hg₂ hC₂ u) = u := by
  have key : 𝓕 (multOp hg₁ hC₁ (multOp hg₂ hC₂ u)) = 𝓕 u := by
    apply Lp.ext
    filter_upwards [fourier_multOp_ae hg₁ hC₁ (multOp hg₂ hC₂ u),
      fourier_multOp_ae hg₂ hC₂ u] with k h1 h2
    rw [h1, h2, ← mul_assoc, hinv k, one_mul]
  exact (Lp.fourierTransformₗᵢ ℝ ℂ).injective key

-- Section 3: Agreement of L² and integral Fourier transforms on L¹ ∩ L²

private def invOneAddSq (x : ℝ) : ℝ := (1 + ‖x‖ ^ (2 : ℕ)) ^ (-1 : ℝ)

private lemma invOneAddSq_pos (x : ℝ) : 0 < invOneAddSq x := by
  unfold invOneAddSq
  exact Real.rpow_pos_of_pos (by positivity) _

private lemma invOneAddSq_le_one (x : ℝ) : invOneAddSq x ≤ 1 := by
  unfold invOneAddSq
  rw [Real.rpow_neg_one]
  exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖x‖])

private lemma invOneAddSq_hasTemperateGrowth : invOneAddSq.HasTemperateGrowth := by
  unfold invOneAddSq
  fun_prop

private lemma memLp_invOneAddSq : MemLp invOneAddSq 2 volume := by
  refine ⟨invOneAddSq_hasTemperateGrowth.1.continuous.aestronglyMeasurable, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top]
  have hint : Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹) volume := integrable_inv_one_add_sq
  have hle : ∀ x : ℝ, ‖invOneAddSq x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal ((1 + x ^ 2)⁻¹) := by
    intro x
    have hpos : 0 ≤ invOneAddSq x := (invOneAddSq_pos x).le
    have hle1 : invOneAddSq x ≤ 1 := invOneAddSq_le_one x
    have hsq : invOneAddSq x ^ (2 : ℕ) ≤ invOneAddSq x := by nlinarith
    have heq : invOneAddSq x = (1 + x ^ 2)⁻¹ := by
      simp [invOneAddSq, Real.rpow_neg_one, Real.norm_eq_abs, sq_abs]
    rw [Real.enorm_eq_ofReal hpos, ENNReal.ofReal_rpow_of_nonneg hpos (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_two]
    exact ENNReal.ofReal_le_ofReal (hsq.trans_eq heq)
  calc
    ∫⁻ x, ‖invOneAddSq x‖ₑ ^ (2 : ℝ) ∂volume
        ≤ ∫⁻ x, ENNReal.ofReal ((1 + x ^ 2)⁻¹) ∂volume := lintegral_mono hle
    _ < ⊤ := by
        exact (hasFiniteIntegral_iff_ofReal
          (ae_of_all _ fun x => show (0 : ℝ) ≤ (1 + x ^ 2)⁻¹ by positivity)).mp hint.hasFiniteIntegral

private lemma fourier_Lp_ae_eq_fourierIntegral (u : UnweightedL2)
    (hu : Integrable (u : ℝ → ℂ) volume) :
    (((𝓕 u : UnweightedL2) : ℝ → ℂ)) =ᵐ[volume] 𝓕 (u : ℝ → ℂ) := by
  have hF_cont : Continuous (𝓕 (u : ℝ → ℂ)) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ ℝ) continuous_fourierChar
      continuous_inner hu
  have hF_bdd : ∀ ξ : ℝ, ‖𝓕 (u : ℝ → ℂ) ξ‖ ≤ ∫ x, ‖u x‖ ∂volume := by
    intro ξ
    rw [fourier_real_eq_integral_exp_smul]
    calc
      ‖∫ x : ℝ, cexp (↑(-2 * π * x * ξ) * I) • u x‖
          ≤ ∫ x : ℝ, ‖cexp (↑(-2 * π * x * ξ) * I) • u x‖ :=
            norm_integral_le_integral_norm _
      _ = ∫ x : ℝ, ‖u x‖ := by
            congr 1 with x
            rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hd1 : MemLp (fun ξ : ℝ => (invOneAddSq ξ : ℂ) * (𝓕 u : UnweightedL2) ξ) 2 volume := by
    refine MemLp.mono' (Lp.memLp (𝓕 u)).norm
      ((Complex.continuous_ofReal.comp invOneAddSq_hasTemperateGrowth.1.continuous).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable (𝓕 u))) ?_
    filter_upwards with ξ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (invOneAddSq_pos ξ).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (invOneAddSq_le_one ξ)
  have hd2 : MemLp (fun ξ : ℝ => (invOneAddSq ξ : ℂ) * 𝓕 (u : ℝ → ℂ) ξ) 2 volume := by
    refine MemLp.mono' (memLp_invOneAddSq.const_mul (∫ x, ‖u x‖ ∂volume))
      ((Complex.continuous_ofReal.comp invOneAddSq_hasTemperateGrowth.1.continuous).aestronglyMeasurable.mul
        hF_cont.aestronglyMeasurable) ?_
    filter_upwards with ξ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (invOneAddSq_pos ξ).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hF_bdd ξ) (invOneAddSq_pos ξ).le
  set d : UnweightedL2 := hd1.toLp _ - hd2.toLp _
  have hinner_zero : ∀ ψ : 𝓢(ℝ, ℂ), ⟪ψ.toLp 2 volume, d⟫_ℂ = 0 := by
    intro ψ
    set ψ₁ : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ invOneAddSq ψ
    have hψ₁ : ∀ ξ : ℝ, ψ₁ ξ = invOneAddSq ξ • ψ ξ :=
      SchwartzMap.smulLeftCLM_apply_apply invOneAddSq_hasTemperateGrowth ψ
    have hterm1 : ⟪ψ.toLp 2 volume, hd1.toLp _⟫_ℂ =
        ∫ x : ℝ, conj ((𝓕⁻ ψ₁ : 𝓢(ℝ, ℂ)) x) * u x := by
      have heq1 : ⟪ψ.toLp 2 volume, hd1.toLp _⟫_ℂ = ⟪ψ₁.toLp 2 volume, 𝓕 u⟫_ℂ := by
        rw [L2.inner_def, L2.inner_def]
        apply integral_congr_ae
        filter_upwards [ψ.coeFn_toLp 2 volume, hd1.coeFn_toLp, ψ₁.coeFn_toLp 2 volume] with ξ hψ h1 h2
        rw [hψ, h1, h2, hψ₁, RCLike.inner_apply, RCLike.inner_apply, Complex.real_smul,
          map_mul, Complex.conj_ofReal]
        ring
      rw [heq1]
      conv_lhs => rw [← FourierInvPair.fourier_fourierInv_eq (F := 𝓢(ℝ, ℂ)) ψ₁]
      rw [← SchwartzMap.toLp_fourier_eq, Lp.inner_fourier_eq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(𝓕⁻ ψ₁).coeFn_toLp 2 volume] with x hx
      rw [hx, RCLike.inner_apply, mul_comm]
    have hterm2 : ⟪ψ.toLp 2 volume, hd2.toLp _⟫_ℂ =
        ∫ x : ℝ, conj ((𝓕⁻ ψ₁ : 𝓢(ℝ, ℂ)) x) * u x := by
      have heq2 : ⟪ψ.toLp 2 volume, hd2.toLp _⟫_ℂ =
          ∫ ξ : ℝ, conj (ψ₁ ξ) * 𝓕 (u : ℝ → ℂ) ξ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [ψ.coeFn_toLp 2 volume, hd2.coeFn_toLp] with ξ hψ h2
        rw [hψ, h2, hψ₁, RCLike.inner_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
        ring
      rw [heq2]
      have hfub := VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip (innerSL ℂ)
        (L := innerₗ ℝ) continuous_fourierChar continuous_inner hu (ψ₁.integrable (μ := (volume : Measure ℝ)))
      rw [flip_innerₗ] at hfub
      have hfub' : ∫ x : ℝ, conj (ψ₁ x) * VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ)
            (u : ℝ → ℂ) x =
          ∫ x : ℝ, conj (VectorFourier.fourierIntegral 𝐞 volume (-innerₗ ℝ) (ψ₁ : ℝ → ℂ) x) * u x := by
        have h := congrArg (starRingEnd ℂ) hfub
        simp only [innerSL_apply_apply, RCLike.inner_apply] at h
        rw [← integral_conj, ← integral_conj] at h
        simp only [map_mul, starRingEnd_self_apply] at h
        exact h
      calc ∫ ξ : ℝ, conj (ψ₁ ξ) * 𝓕 (u : ℝ → ℂ) ξ
          = ∫ x : ℝ, conj (ψ₁ x) * VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ)
              (u : ℝ → ℂ) x := rfl
        _ = ∫ x : ℝ, conj (VectorFourier.fourierIntegral 𝐞 volume (-innerₗ ℝ) (ψ₁ : ℝ → ℂ) x) * u x :=
            hfub'
        _ = ∫ x : ℝ, conj ((𝓕⁻ ψ₁ : 𝓢(ℝ, ℂ)) x) * u x := by
            congr 1; funext x; rw [SchwartzMap.fourierInv_coe]; try rfl
    rw [inner_sub_right, hterm1, hterm2, sub_self]
  have hd_zero : d = 0 := by
    have hall : ∀ h : UnweightedL2, ⟪h, d⟫_ℂ = 0 := by
      intro h
      refine (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top).induction_on h
        (isClosed_eq (continuous_id.inner continuous_const) continuous_const) ?_
      intro ψ
      exact hinner_zero ψ
    exact inner_self_eq_zero.mp (hall d)
  have hzero_ae : (d : ℝ → ℂ) =ᵐ[volume] 0 := by
    rw [hd_zero]
    exact Lp.coeFn_zero ℂ 2 volume
  filter_upwards [hzero_ae, Lp.coeFn_sub (hd1.toLp _) (hd2.toLp _), hd1.coeFn_toLp, hd2.coeFn_toLp]
    with ξ h0 hsub h1 h2
  have hdiff : (invOneAddSq ξ : ℂ) * ((𝓕 u : UnweightedL2) ξ - 𝓕 (u : ℝ → ℂ) ξ) = 0 := by
    rw [mul_sub, ← h1, ← h2]
    have : (hd1.toLp _ - hd2.toLp _ : UnweightedL2) ξ = 0 := h0
    simpa only [Pi.sub_apply, hsub] using this
  have hne : (invOneAddSq ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (invOneAddSq_pos ξ).ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hne)

-- Section 4: Holomorphic Laplace-Fourier transform and Cauchy contour shift

private def unitInterval (n : ℤ) : Set ℝ := Set.Ico (n : ℝ) ((n : ℝ) + 1)

private lemma measurableSet_unitInterval (n : ℤ) : MeasurableSet (unitInterval n) :=
  measurableSet_Ico

private def laplaceFourier (n : ℤ) (u : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ x in unitInterval n, cexp (-2 * π * I * (x : ℂ) * z) * u x

private lemma norm_cexp_fourier_kernel (x : ℝ) (z : ℂ) :
    ‖cexp (-2 * π * I * (x : ℂ) * z)‖ = Real.exp (2 * π * x * z.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [mul_re, neg_re, ofReal_re, ofReal_im, I_re, I_im, mul_im, neg_im,
    Complex.re_ofNat, Complex.im_ofNat]
  ring

private lemma abs_le_of_mem_unitInterval {n : ℤ} {x : ℝ} (hx : x ∈ unitInterval n) :
    |x| ≤ |(n : ℝ)| + 1 := by
  rcases hx with ⟨h1, h2⟩
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (n : ℝ)]
  · linarith [le_abs_self (n : ℝ)]

private lemma differentiable_laplaceFourier (n : ℤ) {u : ℝ → ℂ}
    (hu : IntegrableOn u (unitInterval n) volume) :
    Differentiable ℂ (laplaceFourier n u) := by
  intro z₀
  let R : ℝ := |(n : ℝ)| + 1
  let B : ℝ := 2 * π * R * Real.exp (2 * π * R * (‖z₀‖ + 1))
  have hR : 0 ≤ R := by positivity
  have hstep := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (unitInterval n))
    (s := Metric.ball z₀ 1)
    (F := fun z x => cexp (-2 * π * I * (x : ℂ) * z) * u x)
    (F' := fun z x => (-2 * π * I * (x : ℂ)) * cexp (-2 * π * I * (x : ℂ) * z) * u x)
    (bound := fun x => B * ‖u x‖)
    (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Filter.Eventually.of_forall fun z =>
      (Continuous.aestronglyMeasurable (by fun_prop)).mul hu.aestronglyMeasurable)
    (by
      refine Integrable.mono' (hu.norm.const_mul (Real.exp (2 * π * R * ‖z₀‖)))
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul hu.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem (measurableSet_unitInterval n)] with x hx
      rw [norm_mul, norm_cexp_fourier_kernel]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      have h1 : x * z₀.im ≤ R * ‖z₀‖ := by
        calc
          x * z₀.im ≤ |x * z₀.im| := le_abs_self _
          _ = |x| * |z₀.im| := abs_mul x z₀.im
          _ ≤ R * ‖z₀‖ := mul_le_mul (abs_le_of_mem_unitInterval hx) (Complex.abs_im_le_norm z₀)
              (abs_nonneg _) hR
      nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * π)])
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul hu.aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem (measurableSet_unitInterval n)] with x hx z hz
      have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
        have hdist : ‖z - z₀‖ < 1 := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hz
        linarith [norm_sub_norm_le z z₀]
      have hx_le : |x| ≤ R := abs_le_of_mem_unitInterval hx
      rw [norm_mul, norm_mul, norm_cexp_fourier_kernel]
      have hcoeff : ‖-2 * (π : ℂ) * I * (x : ℂ)‖ ≤ 2 * π * R := by
        simp only [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Real.norm_eq_abs]
        nlinarith [mul_le_mul_of_nonneg_left hx_le (by positivity : (0 : ℝ) ≤ 2 * π)]
      have hexp : Real.exp (2 * π * x * z.im) ≤ Real.exp (2 * π * R * (‖z₀‖ + 1)) := by
        apply Real.exp_le_exp.mpr
        have hxz : x * z.im ≤ R * (‖z₀‖ + 1) := by
          calc
            x * z.im ≤ |x * z.im| := le_abs_self _
            _ = |x| * |z.im| := abs_mul x z.im
            _ ≤ R * ‖z‖ := mul_le_mul hx_le (Complex.abs_im_le_norm z) (abs_nonneg _) hR
            _ ≤ R * (‖z₀‖ + 1) := mul_le_mul_of_nonneg_left hz_norm hR
        nlinarith [Real.pi_pos]
      have hmul : ‖-2 * (π : ℂ) * I * (x : ℂ)‖ * Real.exp (2 * π * x * z.im) ≤ B :=
        mul_le_mul hcoeff hexp (Real.exp_pos _).le (by positivity)
      exact mul_le_mul_of_nonneg_right hmul (norm_nonneg _))
    (hu.norm.const_mul B)
    (Filter.Eventually.of_forall fun x z _ => by
      have h1 : HasDerivAt (fun w : ℂ => -2 * π * I * (x : ℂ) * w) (-2 * π * I * (x : ℂ)) z := by
        simpa using (hasDerivAt_id z).const_mul (-2 * π * I * (x : ℂ))
      have h2 := h1.cexp.mul_const (u x)
      have h3 : (-2 * π * I * (x : ℂ)) * cexp (-2 * π * I * (x : ℂ) * z) * u x =
          cexp (-2 * π * I * (x : ℂ) * z) * (-2 * π * I * (x : ℂ)) * u x := by ring
      show HasDerivAt (fun w : ℂ => cexp (-2 * π * I * (x : ℂ) * w) * u x)
        ((-2 * π * I * (x : ℂ)) * cexp (-2 * π * I * (x : ℂ) * z) * u x) z
      rw [h3]
      exact h2)
  exact hstep.2.differentiableAt

private lemma norm_laplaceFourier_le {n : ℤ} {u : ℝ → ℂ} (hu : IntegrableOn u (unitInterval n) volume)
    {k₀ : ℝ} (hk₀ : 0 < k₀) {z : ℂ} (hz : z ∈ strip k₀) :
    ‖laplaceFourier n u z‖ ≤
      Real.exp (2 * π * k₀ * (|(n : ℝ)| + 1)) * ∫ x in unitInterval n, ‖u x‖ := by
  unfold laplaceFourier
  have hzim : |z.im| ≤ k₀ := abs_le.mpr hz
  have hR : 0 ≤ |(n : ℝ)| + 1 := by positivity
  have hpoint : ∀ x ∈ unitInterval n,
      ‖cexp (-2 * π * I * (x : ℂ) * z) * u x‖ ≤
        Real.exp (2 * π * k₀ * (|(n : ℝ)| + 1)) * ‖u x‖ := by
    intro x hx
    rw [norm_mul, norm_cexp_fourier_kernel]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    have hxz : x * z.im ≤ (|(n : ℝ)| + 1) * k₀ := by
      calc
        x * z.im ≤ |x * z.im| := le_abs_self _
        _ = |x| * |z.im| := abs_mul x z.im
        _ ≤ (|(n : ℝ)| + 1) * k₀ :=
          mul_le_mul (abs_le_of_mem_unitInterval hx) hzim (abs_nonneg _) hR
    nlinarith [mul_le_mul_of_nonneg_left hxz (by positivity : (0 : ℝ) ≤ 2 * π)]
  have hint_lhs : IntegrableOn (fun x : ℝ => ‖cexp (-2 * π * I * (x : ℂ) * z) * u x‖)
      (unitInterval n) volume := by
    refine Integrable.mono' (hu.norm.const_mul (Real.exp (2 * π * k₀ * (|(n : ℝ)| + 1))))
      (((Continuous.aestronglyMeasurable (by fun_prop)).mul hu.aestronglyMeasurable).norm) ?_
    filter_upwards [ae_restrict_mem (measurableSet_unitInterval n)] with x hx
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hpoint x hx
  calc
    ‖∫ x in unitInterval n, cexp (-2 * π * I * (x : ℂ) * z) * u x‖
        ≤ ∫ x in unitInterval n, ‖cexp (-2 * π * I * (x : ℂ) * z) * u x‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ x in unitInterval n, Real.exp (2 * π * k₀ * (|(n : ℝ)| + 1)) * ‖u x‖ := by
          apply setIntegral_mono_ae_restrict hint_lhs (hu.norm.const_mul _)
          filter_upwards [ae_restrict_mem (measurableSet_unitInterval n)] with x hx
          exact hpoint x hx
    _ = Real.exp (2 * π * k₀ * (|(n : ℝ)| + 1)) * ∫ x in unitInterval n, ‖u x‖ :=
          integral_const_mul _ _

private lemma laplaceFourier_eq_fourierIntegral {n : ℤ} {u : ℝ → ℂ}
    (hsupp : ∀ x, x ∉ unitInterval n → u x = 0) (a ξ : ℝ) :
    laplaceFourier n u ((ξ : ℂ) + (a : ℂ) * I) =
      𝓕 (fun x : ℝ => cexp ((2 * π * a * x : ℝ) : ℂ) * u x) ξ := by
  rw [fourier_real_eq_integral_exp_smul, laplaceFourier]
  have hEq : (fun x : ℝ => cexp (↑(-2 * π * x * ξ) * I) • (cexp ((2 * π * a * x : ℝ) : ℂ) * u x)) =
      (unitInterval n).indicator (fun x : ℝ => cexp (-2 * π * I * (x : ℂ) * ((ξ : ℂ) + (a : ℂ) * I)) * u x) := by
    ext x
    by_cases hx : x ∈ unitInterval n
    · simp only [Set.indicator_of_mem hx, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring_nf
      simp only [I_sq]
      ring
    · simp only [Set.indicator_of_notMem hx, hsupp x hx, mul_zero, smul_zero]
  rw [hEq, integral_indicator (measurableSet_unitInterval n)]

private def gaussianShift (t : ℝ) (z : ℂ) : ℂ :=
  cexp (-(π : ℂ) * (z - (t : ℂ)) ^ (2 : ℕ))

private lemma norm_gaussianShift (t x y : ℝ) :
    ‖gaussianShift t ((x : ℂ) + (y : ℂ) * I)‖ =
      Real.exp (-(π * ((x - t) ^ (2 : ℕ) - y ^ (2 : ℕ)))) := by
  unfold gaussianShift
  rw [Complex.norm_exp]
  congr 1
  simp only [sq, mul_re, neg_re, ofReal_re, ofReal_im, add_re, add_im, sub_re, sub_im,
    I_re, I_im, mul_im, neg_im]
  ring

private lemma cauchy_shift_integral {m : ℂ → ℂ} {k₀ C : ℝ} (hk₀ : 0 < k₀)
    (hm_an : AnalyticOnNhd ℂ m (strip k₀)) (hm_bdd : ∀ z ∈ strip k₀, ‖m z‖ ≤ C)
    {n : ℤ} {u : ℝ → ℂ} (hu : IntegrableOn u (unitInterval n) volume)
    (t : ℝ) {a : ℝ} (ha : a ∈ Set.Icc (-k₀) k₀) :
    let H : ℂ → ℂ := fun z => gaussianShift t z * m z * laplaceFourier n u z
    Integrable (fun ξ : ℝ => H (ξ : ℂ)) volume ∧
    Integrable (fun ξ : ℝ => H ((ξ : ℂ) + (a : ℂ) * I)) volume ∧
    ∫ ξ : ℝ, H (ξ : ℂ) = ∫ ξ : ℝ, H ((ξ : ℂ) + (a : ℂ) * I) := by
  intro H
  have hC0 : 0 ≤ C := by
    have h0 : (0 : ℂ) ∈ strip k₀ := by
      simp only [strip, Set.mem_setOf_eq, Complex.zero_im, Set.mem_Icc]
      exact ⟨by linarith, hk₀.le⟩
    exact (norm_nonneg (m 0)).trans (hm_bdd 0 h0)
  have hDiffF : Differentiable ℂ (laplaceFourier n u) := differentiable_laplaceFourier n hu
  have hDiffG : Differentiable ℂ (gaussianShift t) := by
    unfold gaussianShift
    fun_prop
  have hDiffH : DifferentiableOn ℂ H (strip k₀) :=
    ((hDiffG.differentiableOn.mul hm_an.differentiableOn).mul hDiffF.differentiableOn)
  set Ku : ℝ := Real.exp (2 * π * k₀ * (|(n : ℝ)| + 1)) * ∫ x in unitInterval n, ‖u x‖
  have hKu0 : 0 ≤ Ku := by
    have : 0 ≤ ∫ x in unitInterval n, ‖u x‖ := integral_nonneg fun _ => norm_nonneg _
    positivity
  have hH_bound : ∀ (x y : ℝ), y ∈ Set.Icc (-k₀) k₀ →
      ‖H ((x : ℂ) + (y : ℂ) * I)‖ ≤
        (Real.exp (π * k₀ ^ (2 : ℕ)) * C * Ku) * Real.exp (-(π * (x - t) ^ (2 : ℕ))) := by
    intro x y hy
    have hz : ((x : ℂ) + (y : ℂ) * I) ∈ strip k₀ := by
      show ((x : ℂ) + (y : ℂ) * I).im ∈ Set.Icc (-k₀) k₀
      simpa using hy
    have hy_sq : y ^ (2 : ℕ) ≤ k₀ ^ (2 : ℕ) := by
      have habs : |y| ≤ k₀ := abs_le.mpr hy
      nlinarith [sq_abs y, abs_nonneg y]
    have hG : ‖gaussianShift t ((x : ℂ) + (y : ℂ) * I)‖ ≤
        Real.exp (π * k₀ ^ (2 : ℕ)) * Real.exp (-(π * (x - t) ^ (2 : ℕ))) := by
      rw [norm_gaussianShift, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [Real.pi_pos]
    have hM : ‖m ((x : ℂ) + (y : ℂ) * I)‖ ≤ C := hm_bdd _ hz
    have hF : ‖laplaceFourier n u ((x : ℂ) + (y : ℂ) * I)‖ ≤ Ku :=
      norm_laplaceFourier_le hu hk₀ hz
    calc
      ‖H ((x : ℂ) + (y : ℂ) * I)‖
          = ‖gaussianShift t ((x : ℂ) + (y : ℂ) * I)‖ * ‖m ((x : ℂ) + (y : ℂ) * I)‖ *
              ‖laplaceFourier n u ((x : ℂ) + (y : ℂ) * I)‖ := by
                simp only [H, norm_mul]
      _ ≤ (Real.exp (π * k₀ ^ (2 : ℕ)) * Real.exp (-(π * (x - t) ^ (2 : ℕ)))) * C * Ku := by
            gcongr
      _ = (Real.exp (π * k₀ ^ (2 : ℕ)) * C * Ku) * Real.exp (-(π * (x - t) ^ (2 : ℕ))) := by
            ring
  have hint_gauss : Integrable (fun x : ℝ => Real.exp (-(π * (x - t) ^ (2 : ℕ)))) volume := by
    have h0 : Integrable (fun x : ℝ => Real.exp (-π * x ^ (2 : ℕ))) volume :=
      integrable_exp_neg_mul_sq Real.pi_pos
    simpa only [neg_mul] using h0.comp_sub_right t
  have hIntLine : ∀ y : ℝ, y ∈ Set.Icc (-k₀) k₀ →
      Integrable (fun ξ : ℝ => H ((ξ : ℂ) + (y : ℂ) * I)) volume := by
    intro y hy
    have hcont : Continuous (fun ξ : ℝ => H ((ξ : ℂ) + (y : ℂ) * I)) := by
      refine hDiffH.continuousOn.comp_continuous (by fun_prop) fun ξ => ?_
      show ((ξ : ℂ) + (y : ℂ) * I).im ∈ Set.Icc (-k₀) k₀
      simpa using hy
    refine Integrable.mono' (hint_gauss.const_mul (Real.exp (π * k₀ ^ (2 : ℕ)) * C * Ku))
      hcont.aestronglyMeasurable ?_
    filter_upwards with ξ
    exact hH_bound ξ y hy
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-k₀) k₀ := ⟨by linarith, hk₀.le⟩
  have hInt0 : Integrable (fun ξ : ℝ => H (ξ : ℂ)) volume := by
    simpa only [ofReal_zero, zero_mul, add_zero] using hIntLine 0 h0_mem
  have hInta : Integrable (fun ξ : ℝ => H ((ξ : ℂ) + (a : ℂ) * I)) volume := hIntLine a ha
  refine ⟨hInt0, hInta, ?_⟩
  let I₀ : ℝ → ℂ := fun R => ∫ ξ in (-R)..R, H (ξ : ℂ)
  let Iₐ : ℝ → ℂ := fun R => ∫ ξ in (-R)..R, H ((ξ : ℂ) + (a : ℂ) * I)
  let Vp : ℝ → ℂ := fun R => ∫ y in (0 : ℝ)..a, H ((R : ℂ) + (y : ℂ) * I)
  let Vm : ℝ → ℂ := fun R => ∫ y in (0 : ℝ)..a, H ((-R : ℂ) + (y : ℂ) * I)
  have hRect : ∀ R : ℝ, I₀ R - Iₐ R + I * Vp R - I * Vm R = 0 := by
    intro R
    have hsub : (Set.uIcc (-R) R ×ℂ Set.uIcc (0 : ℝ) a) ⊆ strip k₀ := by
      intro z hz
      simp only [strip, Set.mem_setOf_eq]
      have hy : z.im ∈ Set.uIcc (0 : ℝ) a := hz.2
      have hsub_y : Set.uIcc (0 : ℝ) a ⊆ Set.Icc (-k₀) k₀ :=
        Set.uIcc_subset_Icc h0_mem ha
      exact hsub_y hy
    have hC := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H (-R : ℂ)
      ((R : ℂ) + (a : ℂ) * I) (hDiffH.mono (by
        simpa only [neg_re, ofReal_re, neg_im, ofReal_im, neg_zero, add_re, mul_re, I_re,
          mul_zero, I_im, sub_zero, add_im, mul_im, mul_one, zero_add, add_zero] using hsub))
    simpa only [neg_re, ofReal_re, neg_im, ofReal_im, neg_zero, ofReal_zero, zero_mul, add_zero,
      add_re, mul_re, I_re, mul_zero, I_im, sub_zero, add_im, mul_im, mul_one, zero_add,
      smul_eq_mul, ofReal_neg] using hC
  have hV_tendsto : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun R : ℝ => ∫ y in (0 : ℝ)..a, H (((sgn * R : ℝ) : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
    intro sgn hsgn
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let M₀ : ℝ := |a| * (Real.exp (π * k₀ ^ (2 : ℕ)) * C * Ku)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun R : ℝ => M₀ * Real.exp (-(π * (R - |t|) ^ (2 : ℕ)))) atTop (𝓝 0) by
        rw [show (0 : ℝ) = M₀ * 0 by ring]
        refine (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)).const_mul M₀
        have h1 : Tendsto (fun R : ℝ => R - |t|) atTop atTop :=
          tendsto_atTop_add_const_right atTop (-|t|) tendsto_id
        have h2 : Tendsto (fun R : ℝ => (R - |t|) ^ (2 : ℕ)) atTop atTop := by
          simpa only [sq] using Tendsto.atTop_mul_atTop₀ h1 h1
        exact (tendsto_const_mul_atTop_of_pos Real.pi_pos).mpr h2)
      (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop |t|).mono fun R hR => ?_)
    have hbound_y : ∀ y ∈ Set.uIoc (0 : ℝ) a,
        ‖H (((sgn * R : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
          (Real.exp (π * k₀ ^ (2 : ℕ)) * C * Ku) * Real.exp (-(π * (R - |t|) ^ (2 : ℕ))) := by
      intro y hy
      have hy_mem : y ∈ Set.Icc (-k₀) k₀ :=
        Set.uIcc_subset_Icc h0_mem ha (Set.uIoc_subset_uIcc hy)
      refine (hH_bound (sgn * R) y hy_mem).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (mul_nonneg (mul_nonneg (Real.exp_pos _).le hC0) hKu0)
      have habs : R - |t| ≤ |sgn * R - t| := by
        have h1 : |sgn * R| = R := by
          rw [abs_mul, hsgn, one_mul, abs_of_nonneg ((abs_nonneg t).trans hR)]
        linarith [abs_sub_abs_le_abs_sub (sgn * R) t]
      have hsq : (R - |t|) ^ (2 : ℕ) ≤ (sgn * R - t) ^ (2 : ℕ) := by
        rw [← sq_abs (sgn * R - t)]
        exact pow_le_pow_left₀ (by linarith) habs 2
      nlinarith [mul_le_mul_of_nonneg_left hsq Real.pi_pos.le]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound_y
    simpa only [sub_zero, M₀, mul_comm |a|, mul_assoc] using hnorm
  have hVp : Tendsto Vp atTop (𝓝 0) := by
    simpa only [one_mul] using hV_tendsto 1 (by norm_num)
  have hVm : Tendsto Vm atTop (𝓝 0) := by
    simpa only [neg_one_mul, ofReal_neg] using hV_tendsto (-1) (by norm_num)
  have hI₀_lim : Tendsto I₀ atTop (𝓝 (∫ ξ : ℝ, H (ξ : ℂ))) :=
    intervalIntegral_tendsto_integral hInt0 tendsto_neg_atTop_atBot tendsto_id
  have hIₐ_lim : Tendsto Iₐ atTop (𝓝 (∫ ξ : ℝ, H ((ξ : ℂ) + (a : ℂ) * I))) :=
    intervalIntegral_tendsto_integral hInta tendsto_neg_atTop_atBot tendsto_id
  have hEq_fun : I₀ = fun R => Iₐ R - I * Vp R + I * Vm R := by
    ext R
    have hR := hRect R
    linear_combination hR
  have hI₀_lim' : Tendsto I₀ atTop (𝓝 (∫ ξ : ℝ, H ((ξ : ℂ) + (a : ℂ) * I))) := by
    rw [hEq_fun]
    have h1 := (hIₐ_lim.sub (hVp.const_mul I)).add (hVm.const_mul I)
    simpa only [mul_zero, sub_zero, add_zero] using h1
  exact tendsto_nhds_unique hI₀_lim hI₀_lim'

-- Section 5: Exponential conjugation identity on unit intervals

private lemma memLp_gaussian_mul_exp (a t : ℝ) :
    MemLp (fun x : ℝ => cexp (-(π : ℂ) * (x : ℂ) ^ (2 : ℕ) + 2 * (π : ℂ) * (-(a : ℂ) + I * (t : ℂ)) * (x : ℂ)))
      2 volume := by
  have hnorm : ∀ x : ℝ,
      ‖cexp (-(π : ℂ) * (x : ℂ) ^ (2 : ℕ) + 2 * (π : ℂ) * (-(a : ℂ) + I * (t : ℂ)) * (x : ℂ))‖ =
        Real.exp (π * a ^ (2 : ℕ)) * Real.exp (-(π * (x + a) ^ (2 : ℕ))) := by
    intro x
    rw [Complex.norm_exp, ← Real.exp_add]
    congr 1
    simp only [sq, add_re, mul_re, neg_re, ofReal_re, ofReal_im, I_re, I_im, mul_im, add_im,
      neg_im, Complex.re_ofNat, Complex.im_ofNat,
      mul_zero, mul_one, zero_mul, one_mul, sub_zero, add_zero, zero_add]
    ring
  have hcont : Continuous (fun x : ℝ =>
      cexp (-(π : ℂ) * (x : ℂ) ^ (2 : ℕ) + 2 * (π : ℂ) * (-(a : ℂ) + I * (t : ℂ)) * (x : ℂ))) := by
    fun_prop
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top]
  have hint : Integrable (fun x : ℝ =>
      (Real.exp (π * a ^ (2 : ℕ)) * Real.exp (-(π * (x + a) ^ (2 : ℕ)))) ^ (2 : ℕ)) volume := by
    have h1 : Integrable (fun x : ℝ => Real.exp (-(2 * π) * x ^ (2 : ℕ))) volume :=
      integrable_exp_neg_mul_sq (by positivity)
    have h2 : Integrable (fun x : ℝ =>
        Real.exp (2 * π * a ^ (2 : ℕ)) * Real.exp (-(2 * π) * (x + a) ^ (2 : ℕ))) volume :=
      (h1.comp_add_right a).const_mul _
    refine h2.congr (ae_of_all _ fun x => ?_)
    change Real.exp (2 * π * a ^ (2 : ℕ)) * Real.exp (-(2 * π) * (x + a) ^ (2 : ℕ)) =
      (Real.exp (π * a ^ (2 : ℕ)) * Real.exp (-(π * (x + a) ^ (2 : ℕ)))) ^ (2 : ℕ)
    rw [mul_pow, ← Real.exp_nat_mul (π * a ^ (2 : ℕ)) 2,
      ← Real.exp_nat_mul (-(π * (x + a) ^ (2 : ℕ))) 2]
    congr 2 <;> ring
  have hle : ∀ x : ℝ,
      ‖cexp (-(π : ℂ) * (x : ℂ) ^ (2 : ℕ) + 2 * (π : ℂ) * (-(a : ℂ) + I * (t : ℂ)) * (x : ℂ))‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal ((Real.exp (π * a ^ (2 : ℕ)) * Real.exp (-(π * (x + a) ^ (2 : ℕ)))) ^ (2 : ℕ)) := by
    intro x
    rw [ENNReal.rpow_two, ← ofReal_norm, hnorm x]
    exact (ENNReal.ofReal_pow (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) 2).symm
  rw [ENNReal.toReal_ofNat]
  simp_rw [hle]
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => sq_nonneg _)).mp hint.hasFiniteIntegral

private lemma integrable_gaussian_mul_exp (a t : ℝ) :
    Integrable (fun x : ℝ => cexp (-(π : ℂ) * (x : ℂ) ^ (2 : ℕ) + 2 * (π : ℂ) * (-(a : ℂ) + I * (t : ℂ)) * (x : ℂ)))
      volume := by
  simpa only [add_zero] using
    integrable_cexp_quadratic (b := (π : ℂ)) (by simpa using Real.pi_pos)
      (2 * (π : ℂ) * (-(a : ℂ) + I * (t : ℂ))) 0

private lemma fourier_gaussian_mul_exp (a t ξ : ℝ) :
    𝓕 (fun x : ℝ =>
      cexp (-(π : ℂ) * (x : ℂ) ^ (2 : ℕ) +
        2 * (π : ℂ) * (-(a : ℂ) + I * (t : ℂ)) * (x : ℂ))) ξ =
      cexp (-(π : ℂ) * ((ξ : ℂ) - (t : ℂ) - (a : ℂ) * I) ^ (2 : ℕ)) := by
  have h := congrFun
    (fourier_gaussian_pi' (b := (1 : ℂ)) (by simp) (-(a : ℂ) + I * (t : ℂ))) ξ
  have hshift : (ξ : ℂ) + I * (-(a : ℂ) + I * (t : ℂ)) =
      (ξ : ℂ) - (t : ℂ) - (a : ℂ) * I := by
    rw [mul_add, ← mul_assoc I I, Complex.I_mul_I]
    ring
  simpa only [mul_one, div_one, Complex.one_cpow, one_mul, hshift] using h

private lemma exponential_conjugation_unitInterval {m : ℂ → ℂ} {k₀ C : ℝ} (hk₀ : 0 < k₀)
    (hm_an : AnalyticOnNhd ℂ m (strip k₀)) (hm_bdd : ∀ z ∈ strip k₀, ‖m z‖ ≤ C)
    (n : ℤ) (u : UnweightedL2)
    (hsupp : (u : ℝ → ℂ) =ᵐ[volume] (unitInterval n).indicator (u : ℝ → ℂ))
    {a : ℝ} (ha : a ∈ Set.Icc (-k₀) k₀) :
    let hm_cont : Continuous (fun ξ : ℝ => m (ξ : ℂ)) :=
      hm_an.continuousOn.comp_continuous Complex.continuous_ofReal fun ξ => by
        simp only [strip, Set.mem_setOf_eq, ofReal_im, Set.mem_Icc]
        exact ⟨by linarith, hk₀.le⟩
    let hm_bdd' : ∀ ξ : ℝ, ‖m (ξ : ℂ)‖ ≤ C := fun ξ => hm_bdd _ (by
      simp only [strip, Set.mem_setOf_eq, ofReal_im, Set.mem_Icc]
      exact ⟨by linarith, hk₀.le⟩)
    let Mu : UnweightedL2 := multOp hm_cont hm_bdd' u
    ∫⁻ x, ENNReal.ofReal (Real.exp (4 * π * a * x)) * ‖Mu x‖ₑ ^ 2 ∂volume ≤
      ENNReal.ofReal (C ^ (2 : ℕ)) *
        ∫⁻ x, ENNReal.ofReal (Real.exp (4 * π * a * x)) * ‖u x‖ₑ ^ 2 ∂volume := by
  intro hm_cont hm_bdd' Mu
  have hC0 : 0 ≤ C := (norm_nonneg (m 0)).trans (hm_bdd' 0)
  have hm_a_cont : Continuous (fun ξ : ℝ => m ((ξ : ℂ) + (a : ℂ) * I)) :=
    hm_an.continuousOn.comp_continuous (by fun_prop) fun ξ => by
      show ((ξ : ℂ) + (a : ℂ) * I).im ∈ Set.Icc (-k₀) k₀
      simpa using ha
  have hm_a_bdd : ∀ ξ : ℝ, ‖m ((ξ : ℂ) + (a : ℂ) * I)‖ ≤ C := fun ξ => hm_bdd _ (by
    show ((ξ : ℂ) + (a : ℂ) * I).im ∈ Set.Icc (-k₀) k₀
    simpa using ha)
  let u₀ : ℝ → ℂ := (unitInterval n).indicator (u : ℝ → ℂ)
  have hu₀_ae : (u : ℝ → ℂ) =ᵐ[volume] u₀ := hsupp
  have hu₀_memLp : MemLp u₀ 2 volume := (Lp.memLp u).ae_eq hu₀_ae
  have hu₀_intOn : IntegrableOn u₀ (unitInterval n) volume := by
    have hfin : volume (unitInterval n) < ⊤ := by
      simp [unitInterval, Real.volume_Ico]
    haveI : IsFiniteMeasure (volume.restrict (unitInterval n)) := ⟨by simpa using hfin⟩
    exact (hu₀_memLp.restrict (unitInterval n)).integrable one_le_two
  have hu₀_int : Integrable u₀ volume := by
    rw [← integrableOn_univ]
    have : u₀ = (unitInterval n).indicator u₀ := by
      ext x
      by_cases hx : x ∈ unitInterval n <;> simp [u₀, hx]
    rw [this, integrableOn_indicator_iff (measurableSet_unitInterval n)]
    simpa [Set.univ_inter] using hu₀_intOn
  have hu_int : Integrable (u : ℝ → ℂ) volume := hu₀_int.congr hu₀_ae.symm
  let ea_u_fun : ℝ → ℂ := fun x => cexp ((2 * π * a * x : ℝ) : ℂ) * u₀ x
  have hea_bdd : ∀ x ∈ unitInterval n,
      ‖cexp ((2 * π * a * x : ℝ) : ℂ)‖ ≤ Real.exp (2 * π * k₀ * (|(n : ℝ)| + 1)) := by
    intro x hx
    rw [Complex.norm_exp, ofReal_re]
    apply Real.exp_le_exp.mpr
    have ha_abs : |a| ≤ k₀ := abs_le.mpr ha
    have hax : a * x ≤ k₀ * (|(n : ℝ)| + 1) := by
      calc
        a * x ≤ |a * x| := le_abs_self _
        _ = |a| * |x| := abs_mul a x
        _ ≤ k₀ * (|(n : ℝ)| + 1) :=
          mul_le_mul ha_abs (abs_le_of_mem_unitInterval hx) (abs_nonneg _) hk₀.le
    nlinarith [Real.pi_pos]
  have hea_memLp : MemLp ea_u_fun 2 volume := by
    refine MemLp.mono' (hu₀_memLp.norm.const_mul (Real.exp (2 * π * k₀ * (|(n : ℝ)| + 1))))
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul hu₀_memLp.aestronglyMeasurable) ?_
    filter_upwards with x
    by_cases hx : x ∈ unitInterval n
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hea_bdd x hx) (norm_nonneg _)
    · simp only [ea_u_fun, u₀, Set.indicator_of_notMem hx, mul_zero, norm_zero]
      positivity
  have hea_int : Integrable ea_u_fun volume := by
    refine Integrable.mono' (hu₀_int.norm.const_mul (Real.exp (2 * π * k₀ * (|(n : ℝ)| + 1))))
      hea_memLp.aestronglyMeasurable ?_
    filter_upwards with x
    by_cases hx : x ∈ unitInterval n
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hea_bdd x hx) (norm_nonneg _)
    · simp only [ea_u_fun, u₀, Set.indicator_of_notMem hx, mul_zero, norm_zero]
      positivity
  let ea_u : UnweightedL2 := hea_memLp.toLp ea_u_fun
  let v : UnweightedL2 := multOp hm_a_cont hm_a_bdd ea_u
  have hv_norm : ‖v‖ ≤ C * ‖ea_u‖ := norm_multOp_le hm_a_cont hm_a_bdd ea_u
  have hFu_ae : (((𝓕 u : UnweightedL2) : ℝ → ℂ)) =ᵐ[volume] fun ξ => laplaceFourier n u₀ (ξ : ℂ) := by
    filter_upwards [fourier_Lp_ae_eq_fourierIntegral u hu_int] with ξ hξ
    rw [hξ]
    have h1 : 𝓕 (u : ℝ → ℂ) ξ = 𝓕 u₀ ξ := by
      rw [fourier_real_eq_integral_exp_smul, fourier_real_eq_integral_exp_smul]
      apply integral_congr_ae
      filter_upwards [hu₀_ae] with x hx
      rw [hx]
    rw [h1]
    have h2 := laplaceFourier_eq_fourierIntegral (u := u₀)
      (fun x hx => Set.indicator_of_notMem hx _) 0 ξ
    simpa only [ofReal_zero, zero_mul, add_zero, mul_zero, Complex.exp_zero, one_mul] using h2.symm
  have hFea_ae : (((𝓕 ea_u : UnweightedL2) : ℝ → ℂ)) =ᵐ[volume]
      fun ξ => laplaceFourier n u₀ ((ξ : ℂ) + (a : ℂ) * I) := by
    have hea_u_int : Integrable (ea_u : ℝ → ℂ) volume := hea_int.congr hea_memLp.coeFn_toLp.symm
    filter_upwards [fourier_Lp_ae_eq_fourierIntegral ea_u hea_u_int] with ξ hξ
    rw [hξ]
    have h1 : 𝓕 (ea_u : ℝ → ℂ) ξ = 𝓕 ea_u_fun ξ := by
      rw [fourier_real_eq_integral_exp_smul, fourier_real_eq_integral_exp_smul]
      apply integral_congr_ae
      filter_upwards [hea_memLp.coeFn_toLp] with x hx
      rw [hx]
    rw [h1]
    exact (laplaceFourier_eq_fourierIntegral (u := u₀)
      (fun x hx => Set.indicator_of_notMem hx _) a ξ).symm
  let w₁ : ℝ → ℂ := fun x => cexp (-(π : ℂ) * (x : ℂ) ^ (2 : ℕ)) * Mu x
  let w₂ : ℝ → ℂ := fun x => cexp (-(π : ℂ) * (x : ℂ) ^ (2 : ℕ) - 2 * (π : ℂ) * (a : ℂ) * (x : ℂ)) * v x
  let w_fun : ℝ → ℂ := fun x => w₁ x - w₂ x
  have hgauss0_memLp : MemLp (fun x : ℝ => cexp (-(π : ℂ) * (x : ℂ) ^ (2 : ℕ))) 2 volume := by
    simpa only [neg_zero, ofReal_zero, mul_zero, add_zero, zero_mul] using memLp_gaussian_mul_exp 0 0
  have hgaussa_memLp : MemLp (fun x : ℝ => cexp (-(π : ℂ) * (x : ℂ) ^ (2 : ℕ) - 2 * (π : ℂ) * (a : ℂ) * (x : ℂ))) 2 volume := by
    refine (memLp_gaussian_mul_exp a 0).ae_eq (ae_of_all _ fun x => ?_)
    congr 1
    simp only [ofReal_zero, mul_zero, add_zero]
    ring
  have hw₁_memLp : MemLp w₁ 2 volume := by
    refine MemLp.mono' (Lp.memLp Mu).norm
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul (Lp.aestronglyMeasurable Mu)) ?_
    filter_upwards with x
    rw [norm_mul, Complex.norm_exp]
    have hle1 : Real.exp (-(π * x ^ (2 : ℕ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg x])
    have hre : (-(π : ℂ) * (x : ℂ) ^ (2 : ℕ)).re = -(π * x ^ (2 : ℕ)) := by
      simp [sq, mul_re, neg_re, ofReal_re, ofReal_im]
    rw [hre]
    exact mul_le_of_le_one_left (norm_nonneg _) hle1
  have hw₂_memLp : MemLp w₂ 2 volume := by
    refine MemLp.mono' ((Lp.memLp v).norm.const_mul (Real.exp (π * a ^ (2 : ℕ))))
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul (Lp.aestronglyMeasurable v)) ?_
    filter_upwards with x
    rw [norm_mul, Complex.norm_exp]
    have hre : (-(π : ℂ) * (x : ℂ) ^ (2 : ℕ) - 2 * (π : ℂ) * (a : ℂ) * (x : ℂ)).re =
        π * a ^ (2 : ℕ) - π * (x + a) ^ (2 : ℕ) := by
      simp only [sq, sub_re, mul_re, mul_im, neg_re, neg_im, ofReal_re, ofReal_im,
        Complex.re_ofNat, Complex.im_ofNat,
        mul_zero, zero_mul, sub_zero, add_zero, zero_add]
      ring
    rw [hre]
    have hle : Real.exp (π * a ^ (2 : ℕ) - π * (x + a) ^ (2 : ℕ)) ≤ Real.exp (π * a ^ (2 : ℕ)) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, sq_nonneg (x + a)])
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  have hw₁_int : Integrable w₁ volume := hgauss0_memLp.integrable_mul (Lp.memLp Mu)
  have hw₂_int : Integrable w₂ volume := hgaussa_memLp.integrable_mul (Lp.memLp v)
  have hw_memLp : MemLp w_fun 2 volume := hw₁_memLp.sub hw₂_memLp
  have hw_int : Integrable w_fun volume := hw₁_int.sub hw₂_int
  let w : UnweightedL2 := hw_memLp.toLp w_fun
  have hFw_zero : ∀ t : ℝ, 𝓕 w_fun t = 0 := by
    intro t
    let gt_fun : ℝ → ℂ := fun x =>
      cexp (-(π : ℂ) * (x : ℂ) ^ (2 : ℕ) + 2 * (π : ℂ) * (-(0 : ℂ) + I * (t : ℂ)) * (x : ℂ))
    let ht_fun : ℝ → ℂ := fun x =>
      cexp (-(π : ℂ) * (x : ℂ) ^ (2 : ℕ) + 2 * (π : ℂ) * (-(a : ℂ) + I * (t : ℂ)) * (x : ℂ))
    have hgt_memLp : MemLp gt_fun 2 volume := memLp_gaussian_mul_exp 0 t
    have hht_memLp : MemLp ht_fun 2 volume := memLp_gaussian_mul_exp a t
    have hgt_int : Integrable gt_fun volume := integrable_gaussian_mul_exp 0 t
    have hht_int : Integrable ht_fun volume := integrable_gaussian_mul_exp a t
    let gt : UnweightedL2 := hgt_memLp.toLp gt_fun
    let ht : UnweightedL2 := hht_memLp.toLp ht_fun
    have hgt_fourier : (((𝓕 gt : UnweightedL2) : ℝ → ℂ)) =ᵐ[volume]
        fun ξ => cexp (-(π : ℂ) * ((ξ : ℂ) - (t : ℂ)) ^ (2 : ℕ)) := by
      have hgt_int' : Integrable (gt : ℝ → ℂ) volume := hgt_int.congr hgt_memLp.coeFn_toLp.symm
      filter_upwards [fourier_Lp_ae_eq_fourierIntegral gt hgt_int'] with ξ hξ
      rw [hξ]
      have h1 : 𝓕 (gt : ℝ → ℂ) ξ = 𝓕 gt_fun ξ := by
        rw [fourier_real_eq_integral_exp_smul, fourier_real_eq_integral_exp_smul]
        apply integral_congr_ae
        filter_upwards [hgt_memLp.coeFn_toLp] with x hx
        rw [hx]
      rw [h1]
      simpa only [ofReal_zero, zero_mul, sub_zero] using fourier_gaussian_mul_exp 0 t ξ
    have hht_fourier : (((𝓕 ht : UnweightedL2) : ℝ → ℂ)) =ᵐ[volume]
        fun ξ => cexp (-(π : ℂ) * ((ξ : ℂ) - (t : ℂ) - (a : ℂ) * I) ^ (2 : ℕ)) := by
      have hht_int' : Integrable (ht : ℝ → ℂ) volume := hht_int.congr hht_memLp.coeFn_toLp.symm
      filter_upwards [fourier_Lp_ae_eq_fourierIntegral ht hht_int'] with ξ hξ
      rw [hξ]
      have h1 : 𝓕 (ht : ℝ → ℂ) ξ = 𝓕 ht_fun ξ := by
        rw [fourier_real_eq_integral_exp_smul, fourier_real_eq_integral_exp_smul]
        apply integral_congr_ae
        filter_upwards [hht_memLp.coeFn_toLp] with x hx
        rw [hx]
      rw [h1]
      exact fourier_gaussian_mul_exp a t ξ
    have hpart1 : ∫ x : ℝ, cexp (↑(-2 * π * x * t) * I) • w₁ x =
        ∫ ξ : ℝ, gaussianShift t (ξ : ℂ) * m (ξ : ℂ) * laplaceFourier n u₀ (ξ : ℂ) := by
      have hlhs : (∫ x : ℝ, cexp (↑(-2 * π * x * t) * I) • w₁ x) = inner ℂ gt Mu := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hgt_memLp.coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply', smul_eq_mul]
        simp only [w₁, gt_fun, ← mul_assoc, ← Complex.exp_conj, ← Complex.exp_add]
        congr 2
        simp only [map_add, map_mul, map_neg, map_zero, Complex.conj_ofReal, Complex.conj_I,
          map_pow, map_ofNat]
        push_cast
        ring
      rw [hlhs, ← Lp.inner_fourier_eq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hgt_fourier, fourier_multOp_ae hm_cont hm_bdd' u, hFu_ae] with ξ h1 h2 h3
      rw [RCLike.inner_apply', h1, h2, h3, ← Complex.exp_conj, gaussianShift, mul_assoc]
      simp only [map_mul, map_neg, map_sub, map_pow, Complex.conj_ofReal]
    have hpart2 : ∫ x : ℝ, cexp (↑(-2 * π * x * t) * I) • w₂ x =
        ∫ ξ : ℝ, gaussianShift t ((ξ : ℂ) + (a : ℂ) * I) * m ((ξ : ℂ) + (a : ℂ) * I) *
          laplaceFourier n u₀ ((ξ : ℂ) + (a : ℂ) * I) := by
      have hlhs : (∫ x : ℝ, cexp (↑(-2 * π * x * t) * I) • w₂ x) = inner ℂ ht v := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hht_memLp.coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply', smul_eq_mul]
        simp only [w₂, ht_fun, ← mul_assoc, ← Complex.exp_conj, ← Complex.exp_add]
        congr 2
        simp only [map_add, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I,
          map_pow, map_ofNat]
        push_cast
        ring
      rw [hlhs, ← Lp.inner_fourier_eq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hht_fourier, fourier_multOp_ae hm_a_cont hm_a_bdd ea_u, hFea_ae] with ξ h1 h2 h3
      rw [RCLike.inner_apply', h1, h2, h3, ← Complex.exp_conj, gaussianShift, mul_assoc]
      simp only [map_mul, map_neg, map_sub, map_pow, Complex.conj_ofReal, Complex.conj_I,
        mul_neg, sub_neg_eq_add]
      congr 2
      ring
    rw [fourier_real_eq_integral_exp_smul]
    have hsub_int : ∫ x : ℝ, cexp (↑(-2 * π * x * t) * I) • w_fun x =
        (∫ x : ℝ, cexp (↑(-2 * π * x * t) * I) • w₁ x) -
          (∫ x : ℝ, cexp (↑(-2 * π * x * t) * I) • w₂ x) := by
      have hint1 : Integrable (fun x : ℝ => cexp (↑(-2 * π * x * t) * I) • w₁ x) volume :=
        hw₁_int.mono ((by fun_prop : Continuous (fun x : ℝ => cexp (↑(-2 * π * x * t) * I))
          ).aestronglyMeasurable.smul hw₁_int.aestronglyMeasurable)
          (ae_of_all _ fun x => by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
      have hint2 : Integrable (fun x : ℝ => cexp (↑(-2 * π * x * t) * I) • w₂ x) volume :=
        hw₂_int.mono ((by fun_prop : Continuous (fun x : ℝ => cexp (↑(-2 * π * x * t) * I))
          ).aestronglyMeasurable.smul hw₂_int.aestronglyMeasurable)
          (ae_of_all _ fun x => by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
      simpa only [w_fun, smul_sub] using integral_sub hint1 hint2
    rw [hsub_int, hpart1, hpart2, (cauchy_shift_integral hk₀ hm_an hm_bdd hu₀_intOn t ha).2.2, sub_self]
  have hw_zero : w = 0 := by
    have hw_int' : Integrable (w : ℝ → ℂ) volume := hw_int.congr hw_memLp.coeFn_toLp.symm
    have hFw_zero_Lp : 𝓕 w = 0 := by
      apply Lp.ext
      filter_upwards [fourier_Lp_ae_eq_fourierIntegral w hw_int', Lp.coeFn_zero ℂ 2 volume] with t ht h0
      rw [ht, h0]
      have h1 : 𝓕 (w : ℝ → ℂ) t = 𝓕 w_fun t := by
        rw [fourier_real_eq_integral_exp_smul, fourier_real_eq_integral_exp_smul]
        apply integral_congr_ae
        filter_upwards [hw_memLp.coeFn_toLp] with x hx
        rw [hx]
      rw [h1, hFw_zero t]
      rfl
    have hnorm0 : ‖w‖ = 0 := by
      rw [← Lp.norm_fourier_eq, hFw_zero_Lp, norm_zero]
    exact norm_eq_zero.mp hnorm0
  have hv_ae : ∀ᵐ x ∂volume, v x = cexp ((2 * π * a * x : ℝ) : ℂ) * Mu x := by
    have hw0_ae : (w : ℝ → ℂ) =ᵐ[volume] 0 := by
      rw [hw_zero]
      exact Lp.coeFn_zero ℂ 2 volume
    filter_upwards [hw0_ae, hw_memLp.coeFn_toLp] with x h0 h1
    have hdiff : w₁ x = w₂ x := sub_eq_zero.mp (h1.symm.trans h0)
    have hexp_ne : cexp (-(π : ℂ) * (x : ℂ) ^ (2 : ℕ) - 2 * (π : ℂ) * (a : ℂ) * (x : ℂ)) ≠ 0 :=
      Complex.exp_ne_zero _
    have hmul_eq : cexp (-(π : ℂ) * (x : ℂ) ^ (2 : ℕ) - 2 * (π : ℂ) * (a : ℂ) * (x : ℂ)) * v x =
        cexp (-(π : ℂ) * (x : ℂ) ^ (2 : ℕ) - 2 * (π : ℂ) * (a : ℂ) * (x : ℂ)) *
          (cexp ((2 * π * a * x : ℝ) : ℂ) * Mu x) := by
      rw [← mul_assoc, ← Complex.exp_add]
      have hexp : -(π : ℂ) * (x : ℂ) ^ (2 : ℕ) - 2 * (π : ℂ) * (a : ℂ) * (x : ℂ) +
          ((2 * π * a * x : ℝ) : ℂ) = -(π : ℂ) * (x : ℂ) ^ (2 : ℕ) := by
        push_cast
        ring
      rw [hexp]
      exact hdiff.symm
    exact mul_left_cancel₀ hexp_ne hmul_eq
  have hlhs_eq : ∫⁻ x, ENNReal.ofReal (Real.exp (4 * π * a * x)) * ‖Mu x‖ₑ ^ 2 ∂volume =
      eLpNorm (v : ℝ → ℂ) 2 volume ^ 2 := by
    rw [eLpNorm_two_sq]
    apply lintegral_congr_ae
    filter_upwards [hv_ae] with x hx
    rw [hx, enorm_mul, mul_pow]
    congr 1
    rw [← ofReal_norm, Complex.norm_exp, ofReal_re,
      ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 2
    ring
  have hrhs_eq : ∫⁻ x, ENNReal.ofReal (Real.exp (4 * π * a * x)) * ‖u x‖ₑ ^ 2 ∂volume =
      eLpNorm (ea_u : ℝ → ℂ) 2 volume ^ 2 := by
    rw [eLpNorm_two_sq]
    apply lintegral_congr_ae
    filter_upwards [hea_memLp.coeFn_toLp, hu₀_ae] with x hx hu
    rw [hx]
    show _ = ‖cexp ((2 * π * a * x : ℝ) : ℂ) * u₀ x‖ₑ ^ 2
    rw [← hu, enorm_mul, mul_pow]
    congr 1
    rw [← ofReal_norm, Complex.norm_exp, ofReal_re,
      ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 2
    ring
  rw [hlhs_eq, hrhs_eq]
  have hv_eLp : eLpNorm (v : ℝ → ℂ) 2 volume ≤ ENNReal.ofReal C * eLpNorm (ea_u : ℝ → ℂ) 2 volume := by
    rw [← ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top v)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top ea_u)),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0, ← Lp.norm_def, ← Lp.norm_def]
    exact hv_norm
  calc
    eLpNorm (v : ℝ → ℂ) 2 volume ^ 2
        ≤ (ENNReal.ofReal C * eLpNorm (ea_u : ℝ → ℂ) 2 volume) ^ 2 :=
          pow_le_pow_left' hv_eLp 2
    _ = ENNReal.ofReal (C ^ (2 : ℕ)) * eLpNorm (ea_u : ℝ → ℂ) 2 volume ^ 2 := by
          rw [mul_pow, ENNReal.ofReal_pow hC0]

-- Section 6: Off-diagonal exponential decay between unit intervals

private lemma unitInterval_decay {m : ℂ → ℂ} {k₀ C : ℝ} (hk₀ : 0 < k₀)
    (hm_an : AnalyticOnNhd ℂ m (strip k₀)) (hm_bdd : ∀ z ∈ strip k₀, ‖m z‖ ≤ C)
    (j n : ℤ) (u : UnweightedL2)
    (hsupp : (u : ℝ → ℂ) =ᵐ[volume] (unitInterval n).indicator (u : ℝ → ℂ)) :
    let hm_cont : Continuous (fun ξ : ℝ => m (ξ : ℂ)) :=
      hm_an.continuousOn.comp_continuous Complex.continuous_ofReal fun ξ => by
        simp only [strip, Set.mem_setOf_eq, ofReal_im, Set.mem_Icc]
        exact ⟨by linarith, hk₀.le⟩
    let hm_bdd' : ∀ ξ : ℝ, ‖m (ξ : ℂ)‖ ≤ C := fun ξ => hm_bdd _ (by
      simp only [strip, Set.mem_setOf_eq, ofReal_im, Set.mem_Icc]
      exact ⟨by linarith, hk₀.le⟩)
    let Mu : UnweightedL2 := multOp hm_cont hm_bdd' u
    ∫⁻ x in unitInterval j, ‖Mu x‖ₑ ^ 2 ∂volume ≤
      ENNReal.ofReal (C ^ (2 : ℕ) * Real.exp (4 * π * k₀) * Real.exp (-(4 * π * k₀ * |(j - n : ℝ)|))) *
        ∫⁻ x in unitInterval n, ‖u x‖ₑ ^ 2 ∂volume := by
  intro hm_cont hm_bdd' Mu
  have hC0 : 0 ≤ C := (norm_nonneg (m 0)).trans (hm_bdd' 0)
  by_cases hjn : n ≤ j
  · have ha : k₀ ∈ Set.Icc (-k₀) k₀ := ⟨by linarith, le_rfl⟩
    have hexp := exponential_conjugation_unitInterval hk₀ hm_an hm_bdd n u hsupp ha
    have hlow : ENNReal.ofReal (Real.exp (4 * π * k₀ * (j : ℝ))) *
        ∫⁻ x in unitInterval j, ‖Mu x‖ₑ ^ 2 ∂volume ≤
        ∫⁻ x, ENNReal.ofReal (Real.exp (4 * π * k₀ * x)) * ‖Mu x‖ₑ ^ 2 ∂volume := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (setLIntegral_mono' (measurableSet_unitInterval j) fun x hx => ?_).trans
        (setLIntegral_le_lintegral _ _)
      gcongr
      nlinarith [Real.pi_pos, hx.1]
    have hhigh : ∫⁻ x, ENNReal.ofReal (Real.exp (4 * π * k₀ * x)) * ‖u x‖ₑ ^ 2 ∂volume ≤
        ENNReal.ofReal (Real.exp (4 * π * k₀ * ((n : ℝ) + 1))) *
          ∫⁻ x in unitInterval n, ‖u x‖ₑ ^ 2 ∂volume := by
      have h1 : ∫⁻ x, ENNReal.ofReal (Real.exp (4 * π * k₀ * x)) * ‖u x‖ₑ ^ 2 ∂volume =
          ∫⁻ x in unitInterval n, ENNReal.ofReal (Real.exp (4 * π * k₀ * x)) * ‖u x‖ₑ ^ 2 ∂volume := by
        rw [← lintegral_indicator (measurableSet_unitInterval n)]
        apply lintegral_congr_ae
        filter_upwards [hsupp] with x hx
        by_cases hxm : x ∈ unitInterval n
        · simp [hxm]
        · rw [Set.indicator_of_notMem hxm, hx, Set.indicator_of_notMem hxm]
          simp
      rw [h1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' (measurableSet_unitInterval n) fun x hx => ?_
      gcongr
      nlinarith [Real.pi_pos, hx.2]
    have hcomb : ENNReal.ofReal (Real.exp (4 * π * k₀ * (j : ℝ))) *
        ∫⁻ x in unitInterval j, ‖Mu x‖ₑ ^ 2 ∂volume ≤
        ENNReal.ofReal (C ^ (2 : ℕ)) *
          (ENNReal.ofReal (Real.exp (4 * π * k₀ * ((n : ℝ) + 1))) *
            ∫⁻ x in unitInterval n, ‖u x‖ₑ ^ 2 ∂volume) :=
      hlow.trans (hexp.trans (mul_le_mul_right hhigh _))
    have hinv_mul := mul_le_mul_right hcomb (ENNReal.ofReal (Real.exp (-(4 * π * k₀ * (j : ℝ)))))
    have hcancel : ENNReal.ofReal (Real.exp (-(4 * π * k₀ * (j : ℝ)))) *
        ENNReal.ofReal (Real.exp (4 * π * k₀ * (j : ℝ))) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        ENNReal.ofReal_one]
    have hcoeff : ENNReal.ofReal (Real.exp (-(4 * π * k₀ * (j : ℝ)))) *
        (ENNReal.ofReal (C ^ (2 : ℕ)) * ENNReal.ofReal (Real.exp (4 * π * k₀ * ((n : ℝ) + 1)))) =
        ENNReal.ofReal (C ^ (2 : ℕ) * Real.exp (4 * π * k₀) * Real.exp (-(4 * π * k₀ * |(j - n : ℝ)|))) := by
      rw [← ENNReal.ofReal_mul (sq_nonneg C), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      have hjn' : (0 : ℝ) ≤ (j : ℝ) - (n : ℝ) := by exact_mod_cast Int.sub_nonneg.mpr hjn
      rw [abs_of_nonneg hjn']
      calc _ = C ^ 2 * (Real.exp (-(4 * π * k₀ * (j : ℝ))) * Real.exp (4 * π * k₀ * ((n : ℝ) + 1))) := by
            ring
        _ = C ^ 2 * (Real.exp (4 * π * k₀) * Real.exp (-(4 * π * k₀ * ((j : ℝ) - (n : ℝ))))) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
        _ = _ := by ring
    rw [← mul_assoc, hcancel, one_mul,
      ← mul_assoc (ENNReal.ofReal (C ^ (2 : ℕ))), ← mul_assoc, hcoeff] at hinv_mul
    exact hinv_mul
  · have hnj : j < n := Int.lt_of_not_ge hjn
    have ha : -k₀ ∈ Set.Icc (-k₀) k₀ := ⟨le_rfl, by linarith⟩
    have hrate : 4 * π * (-k₀) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) Real.pi_pos.le)
        (neg_nonpos.mpr hk₀.le)
    have hexp := exponential_conjugation_unitInterval hk₀ hm_an hm_bdd n u hsupp ha
    have hlow : ENNReal.ofReal (Real.exp (4 * π * (-k₀) * ((j : ℝ) + 1))) *
        ∫⁻ x in unitInterval j, ‖Mu x‖ₑ ^ 2 ∂volume ≤
        ∫⁻ x, ENNReal.ofReal (Real.exp (4 * π * (-k₀) * x)) * ‖Mu x‖ₑ ^ 2 ∂volume := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (setLIntegral_mono' (measurableSet_unitInterval j) fun x hx => ?_).trans
        (setLIntegral_le_lintegral _ _)
      exact mul_le_mul_left
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx.2.le hrate))) _
    have hhigh : ∫⁻ x, ENNReal.ofReal (Real.exp (4 * π * (-k₀) * x)) * ‖u x‖ₑ ^ 2 ∂volume ≤
        ENNReal.ofReal (Real.exp (4 * π * (-k₀) * (n : ℝ))) *
          ∫⁻ x in unitInterval n, ‖u x‖ₑ ^ 2 ∂volume := by
      have h1 : ∫⁻ x, ENNReal.ofReal (Real.exp (4 * π * (-k₀) * x)) * ‖u x‖ₑ ^ 2 ∂volume =
          ∫⁻ x in unitInterval n, ENNReal.ofReal (Real.exp (4 * π * (-k₀) * x)) * ‖u x‖ₑ ^ 2 ∂volume := by
        rw [← lintegral_indicator (measurableSet_unitInterval n)]
        apply lintegral_congr_ae
        filter_upwards [hsupp] with x hx
        by_cases hxm : x ∈ unitInterval n
        · simp [hxm]
        · rw [Set.indicator_of_notMem hxm, hx, Set.indicator_of_notMem hxm]
          simp
      rw [h1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' (measurableSet_unitInterval n) fun x hx => ?_
      exact mul_le_mul_left
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx.1 hrate))) _
    have hcomb : ENNReal.ofReal (Real.exp (4 * π * (-k₀) * ((j : ℝ) + 1))) *
        ∫⁻ x in unitInterval j, ‖Mu x‖ₑ ^ 2 ∂volume ≤
        ENNReal.ofReal (C ^ (2 : ℕ)) *
          (ENNReal.ofReal (Real.exp (4 * π * (-k₀) * (n : ℝ))) *
            ∫⁻ x in unitInterval n, ‖u x‖ₑ ^ 2 ∂volume) :=
      hlow.trans (hexp.trans (mul_le_mul_right hhigh _))
    have hinv_mul := mul_le_mul_right hcomb (ENNReal.ofReal (Real.exp (-(4 * π * (-k₀) * ((j : ℝ) + 1)))))
    have hcancel : ENNReal.ofReal (Real.exp (-(4 * π * (-k₀) * ((j : ℝ) + 1)))) *
        ENNReal.ofReal (Real.exp (4 * π * (-k₀) * ((j : ℝ) + 1))) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        ENNReal.ofReal_one]
    have hcoeff : ENNReal.ofReal (Real.exp (-(4 * π * (-k₀) * ((j : ℝ) + 1)))) *
        (ENNReal.ofReal (C ^ (2 : ℕ)) * ENNReal.ofReal (Real.exp (4 * π * (-k₀) * (n : ℝ)))) =
        ENNReal.ofReal (C ^ (2 : ℕ) * Real.exp (4 * π * k₀) * Real.exp (-(4 * π * k₀ * |(j - n : ℝ)|))) := by
      rw [← ENNReal.ofReal_mul (sq_nonneg C), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      have hjn' : (j : ℝ) - (n : ℝ) < 0 := sub_neg.mpr (by exact_mod_cast hnj)
      rw [abs_of_neg hjn']
      calc _ = C ^ 2 * (Real.exp (-(4 * π * (-k₀) * ((j : ℝ) + 1))) * Real.exp (4 * π * (-k₀) * (n : ℝ))) := by
            ring
        _ = C ^ 2 * (Real.exp (4 * π * k₀) * Real.exp (-(4 * π * k₀ * -((j : ℝ) - (n : ℝ))))) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
        _ = _ := by ring
    rw [← mul_assoc, hcancel, one_mul,
      ← mul_assoc (ENNReal.ofReal (C ^ (2 : ℕ))), ← mul_assoc, hcoeff] at hinv_mul
    exact hinv_mul

-- Section 7: Peetre-type inequality and weighted off-diagonal decay

private lemma one_add_sq_le_two_mul (a b : ℝ) :
    1 + a ^ (2 : ℕ) ≤ 2 * (1 + b ^ (2 : ℕ)) * (1 + (a - b) ^ (2 : ℕ)) := by
  nlinarith [sq_nonneg (a - 2 * b), sq_nonneg (b * (a - b))]

private lemma peetre_weightSq (γMinus γPlus x y : ℝ) :
    weightSq γMinus γPlus x ≤
      Real.rpow (2 * (1 + (x - y) ^ (2 : ℕ))) (|γMinus| + |γPlus|) * weightSq γMinus γPlus y := by
  let Q : ℝ := 2 * (1 + (x - y) ^ (2 : ℕ))
  let Γ : ℝ := |γMinus| + |γPlus|
  have hQ1 : 1 ≤ Q := by nlinarith [sq_nonneg (x - y)]
  have hQpos : 0 < Q := by linarith
  have hx1 : 1 ≤ 1 + x ^ (2 : ℕ) := by nlinarith [sq_nonneg x]
  have hy1 : 1 ≤ 1 + y ^ (2 : ℕ) := by nlinarith [sq_nonneg y]
  have hxpos : 0 < 1 + x ^ (2 : ℕ) := by linarith
  have hypos : 0 < 1 + y ^ (2 : ℕ) := by linarith
  have hsame : ∀ (γ : ℝ), |γ| ≤ Γ →
      Real.rpow (1 + x ^ (2 : ℕ)) γ ≤ Real.rpow Q Γ * Real.rpow (1 + y ^ (2 : ℕ)) γ := by
    intro γ hγ
    by_cases hγ0 : 0 ≤ γ
    · have h1 : Real.rpow (1 + x ^ (2 : ℕ)) γ ≤ Real.rpow (Q * (1 + y ^ (2 : ℕ))) γ := by
        apply Real.rpow_le_rpow hxpos.le _ hγ0
        have := one_add_sq_le_two_mul x y
        linarith [show Q * (1 + y ^ (2 : ℕ)) = 2 * (1 + y ^ (2 : ℕ)) * (1 + (x - y) ^ (2 : ℕ)) by
          dsimp only [Q]; ring]
      change (1 + x ^ (2 : ℕ)) ^ γ ≤ (Q * (1 + y ^ (2 : ℕ))) ^ γ at h1
      rw [Real.mul_rpow hQpos.le hypos.le] at h1
      have h2 : Real.rpow Q γ ≤ Real.rpow Q Γ :=
        Real.rpow_le_rpow_of_exponent_le hQ1 ((le_abs_self γ).trans hγ)
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos hypos _).le)
    · have hγneg : 0 ≤ -γ := by linarith
      have h1 : Real.rpow (1 + y ^ (2 : ℕ)) (-γ) ≤ Real.rpow (Q * (1 + x ^ (2 : ℕ))) (-γ) := by
        apply Real.rpow_le_rpow hypos.le _ hγneg
        have := one_add_sq_le_two_mul y x
        have hsq : (y - x) ^ (2 : ℕ) = (x - y) ^ (2 : ℕ) := by ring
        rw [hsq] at this
        linarith [show Q * (1 + x ^ (2 : ℕ)) = 2 * (1 + x ^ (2 : ℕ)) * (1 + (x - y) ^ (2 : ℕ)) by
          dsimp only [Q]; ring]
      change (1 + y ^ (2 : ℕ)) ^ (-γ) ≤ (Q * (1 + x ^ (2 : ℕ))) ^ (-γ) at h1
      rw [Real.mul_rpow hQpos.le hxpos.le] at h1
      have h2 : Real.rpow Q (-γ) ≤ Real.rpow Q Γ :=
        Real.rpow_le_rpow_of_exponent_le hQ1 ((neg_le_abs γ).trans hγ)
      have h3 : Real.rpow (1 + y ^ (2 : ℕ)) (-γ) ≤ Real.rpow Q Γ * Real.rpow (1 + x ^ (2 : ℕ)) (-γ) :=
        h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos hxpos _).le)
      have h4 := mul_le_mul_of_nonneg_right h3 (Real.rpow_pos_of_pos hxpos γ).le
      change (1 + y ^ (2 : ℕ)) ^ (-γ) * (1 + x ^ (2 : ℕ)) ^ γ ≤
        (Q ^ Γ * (1 + x ^ (2 : ℕ)) ^ (-γ)) * (1 + x ^ (2 : ℕ)) ^ γ at h4
      rw [mul_assoc, ← Real.rpow_add hxpos, neg_add_cancel, Real.rpow_zero, mul_one] at h4
      apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hypos (-γ))
      change (1 + x ^ (2 : ℕ)) ^ γ * (1 + y ^ (2 : ℕ)) ^ (-γ) ≤
        (Q ^ Γ * (1 + y ^ (2 : ℕ)) ^ γ) * (1 + y ^ (2 : ℕ)) ^ (-γ)
      rw [mul_comm ((1 + x ^ (2 : ℕ)) ^ γ), mul_assoc, ← Real.rpow_add hypos,
        add_neg_cancel, Real.rpow_zero, mul_one]
      exact h4
  have hopp : ∀ (γ₁ γ₂ : ℝ), |γ₁| + |γ₂| = Γ → x * y ≤ 0 →
      Real.rpow (1 + x ^ (2 : ℕ)) γ₁ ≤ Real.rpow Q Γ * Real.rpow (1 + y ^ (2 : ℕ)) γ₂ := by
    intro γ₁ γ₂ hsum hxy
    have hxQ : 1 + x ^ (2 : ℕ) ≤ Q := by
      dsimp only [Q]
      nlinarith [sq_nonneg x, sq_nonneg y]
    have hyQ : 1 + y ^ (2 : ℕ) ≤ Q := by
      dsimp only [Q]
      nlinarith [sq_nonneg x, sq_nonneg y]
    have h1 : Real.rpow (1 + x ^ (2 : ℕ)) γ₁ ≤ Real.rpow Q |γ₁| :=
      (Real.rpow_le_rpow_of_exponent_le hx1 (le_abs_self γ₁)).trans
        (Real.rpow_le_rpow hxpos.le hxQ (abs_nonneg γ₁))
    have h2 : Real.rpow (1 + y ^ (2 : ℕ)) (-γ₂) ≤ Real.rpow Q |γ₂| :=
      (Real.rpow_le_rpow_of_exponent_le hy1 (neg_le_abs γ₂)).trans
        (Real.rpow_le_rpow hypos.le hyQ (abs_nonneg γ₂))
    have hmul : Real.rpow (1 + x ^ (2 : ℕ)) γ₁ * Real.rpow (1 + y ^ (2 : ℕ)) (-γ₂) ≤
        Real.rpow Q Γ := by
      calc
        Real.rpow (1 + x ^ (2 : ℕ)) γ₁ * Real.rpow (1 + y ^ (2 : ℕ)) (-γ₂)
            ≤ Real.rpow Q |γ₁| * Real.rpow Q |γ₂| :=
              mul_le_mul h1 h2 (Real.rpow_pos_of_pos hypos _).le (Real.rpow_pos_of_pos hQpos _).le
        _ = Real.rpow Q (|γ₁| + |γ₂|) := (Real.rpow_add hQpos _ _).symm
        _ = Real.rpow Q Γ := by rw [hsum]
    have hpy := Real.rpow_pos_of_pos hypos γ₂
    have h3 := mul_le_mul_of_nonneg_right hmul hpy.le
    change ((1 + x ^ (2 : ℕ)) ^ γ₁ * (1 + y ^ (2 : ℕ)) ^ (-γ₂)) *
      (1 + y ^ (2 : ℕ)) ^ γ₂ ≤ Q ^ Γ * (1 + y ^ (2 : ℕ)) ^ γ₂ at h3
    rw [mul_assoc, ← Real.rpow_add hypos, neg_add_cancel, Real.rpow_zero, mul_one] at h3
    exact h3
  unfold weightSq
  split_ifs with hx hy hy
  · exact hsame γMinus (le_add_of_nonneg_right (abs_nonneg γPlus))
  · exact hopp γMinus γPlus rfl (by nlinarith [not_lt.mp hy])
  · exact hopp γPlus γMinus (add_comm _ _) (by nlinarith [not_lt.mp hx])
  · exact hsame γPlus (le_add_of_nonneg_left (abs_nonneg γMinus))

private lemma unitInterval_weight_bound (γMinus γPlus : ℝ) {n : ℤ} {x : ℝ}
    (hx : x ∈ unitInterval n) :
    weightSq γMinus γPlus x ≤
      Real.rpow 4 (|γMinus| + |γPlus|) * weightSq γMinus γPlus n := by
  have h0 : 0 ≤ x - (n : ℝ) := by linarith only [hx.1]
  have h1 : x - (n : ℝ) ≤ 1 := by linarith only [hx.2]
  have hdist : 2 * (1 + (x - (n : ℝ)) ^ (2 : ℕ)) ≤ 4 := by nlinarith
  exact (peetre_weightSq γMinus γPlus x n).trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) hdist (add_nonneg (abs_nonneg _) (abs_nonneg _)))
    (weightSq_pos _ _ _).le)

private def decayKernel (k₀ C γMinus γPlus : ℝ) (k : ℤ) : ℝ :=
  C * Real.rpow 4 (|γMinus| + |γPlus|) *
    Real.rpow (2 * (1 + (k : ℝ) ^ (2 : ℕ))) ((|γMinus| + |γPlus|) / 2) *
    Real.exp (2 * π * k₀) * Real.exp (-(2 * π * k₀ * |(k : ℝ)|))

private lemma decayKernel_nonneg {k₀ C : ℝ} (hC0 : 0 ≤ C) (γMinus γPlus : ℝ) (k : ℤ) :
    0 ≤ decayKernel k₀ C γMinus γPlus k := by
  unfold decayKernel
  have h1 : 0 ≤ Real.rpow 4 (|γMinus| + |γPlus|) := (Real.rpow_pos_of_pos (by norm_num) _).le
  have h2 : 0 ≤ Real.rpow (2 * (1 + (k : ℝ) ^ (2 : ℕ))) ((|γMinus| + |γPlus|) / 2) :=
    (Real.rpow_pos_of_pos (by positivity) _).le
  positivity

private lemma summable_decayKernel {k₀ C : ℝ} (hk₀ : 0 < k₀) (hC0 : 0 ≤ C) (γMinus γPlus : ℝ) :
    Summable (decayKernel k₀ C γMinus γPlus) := by
  let Γ : ℝ := |γMinus| + |γPlus|
  let p : ℕ := Nat.ceil Γ
  have hp : Γ ≤ (p : ℝ) := Nat.le_ceil Γ
  let r : ℝ := Real.exp (-(2 * π * k₀))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr_pos.le]
  let Kconst : ℝ := C * Real.rpow 4 Γ * Real.rpow 2 Γ * Real.exp (2 * π * k₀)
  have hK0 : 0 ≤ Kconst := by
    have : 0 ≤ Real.rpow 4 Γ := (Real.rpow_pos_of_pos (by norm_num) _).le
    have : 0 ≤ Real.rpow 2 Γ := (Real.rpow_pos_of_pos (by norm_num) _).le
    positivity
  have hnat : Summable (fun n : ℕ => decayKernel k₀ C γMinus γPlus (n : ℤ)) := by
    have hdom : Summable (fun n : ℕ => Kconst * ((n + 1 : ℝ) ^ p * r ^ n)) := by
      have hs := summable_pow_mul_geometric_of_norm_lt_one p hr_norm
      have hs_shift : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ p * r ^ (n + 1)) :=
        (summable_nat_add_iff 1).mpr hs
      have hs' : Summable (fun n : ℕ => ((n + 1 : ℝ) ^ p * r ^ n)) := by
        refine (hs_shift.mul_right r⁻¹).congr fun n => ?_
        push_cast
        rw [pow_succ, mul_assoc, mul_assoc, mul_inv_cancel₀ hr_pos.ne', mul_one]
      exact hs'.mul_left Kconst
    refine Summable.of_nonneg_of_le (fun n => decayKernel_nonneg hC0 γMinus γPlus n) ?_ hdom
    intro n
    unfold decayKernel
    have hbase : 2 * (1 + ((n : ℤ) : ℝ) ^ (2 : ℕ)) ≤ (2 * ((n : ℝ) + 1)) ^ (2 : ℕ) := by
      simp only [Int.cast_natCast]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hpow : Real.rpow (2 * (1 + ((n : ℤ) : ℝ) ^ (2 : ℕ))) (Γ / 2) ≤
        Real.rpow 2 Γ * ((n : ℝ) + 1) ^ p := by
      have h1 : Real.rpow (2 * (1 + ((n : ℤ) : ℝ) ^ (2 : ℕ))) (Γ / 2) ≤
          Real.rpow ((2 * ((n : ℝ) + 1)) ^ (2 : ℕ)) (Γ / 2) :=
        Real.rpow_le_rpow (by positivity) hbase (by positivity)
      have h2 : Real.rpow ((2 * ((n : ℝ) + 1)) ^ (2 : ℕ)) (Γ / 2) =
          Real.rpow (2 * ((n : ℝ) + 1)) Γ := by
        have hb : 0 ≤ 2 * ((n : ℝ) + 1) := by positivity
        change ((2 * ((n : ℝ) + 1)) ^ (2 : ℕ)) ^ (Γ / 2) = (2 * ((n : ℝ) + 1)) ^ Γ
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hb]
        congr 1
        norm_num <;> ring
      have h3 : Real.rpow (2 * ((n : ℝ) + 1)) Γ = Real.rpow 2 Γ * Real.rpow ((n : ℝ) + 1) Γ :=
        Real.mul_rpow (by norm_num) (by positivity)
      have h4 : Real.rpow ((n : ℝ) + 1) Γ ≤ ((n : ℝ) + 1) ^ p := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) hp
      calc
        Real.rpow (2 * (1 + ((n : ℤ) : ℝ) ^ (2 : ℕ))) (Γ / 2)
            ≤ Real.rpow 2 Γ * Real.rpow ((n : ℝ) + 1) Γ := by linarith [h1, h2, h3]
        _ ≤ Real.rpow 2 Γ * ((n : ℝ) + 1) ^ p :=
              mul_le_mul_of_nonneg_left h4 (Real.rpow_pos_of_pos (by norm_num) _).le
    have hexp : Real.exp (-(2 * π * k₀ * |((n : ℤ) : ℝ)|)) = r ^ n := by
      simp only [r, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← Real.exp_nat_mul]
      congr 1
      ring
    rw [hexp]
    have hmul : C * Real.rpow 4 Γ * Real.rpow (2 * (1 + ((n : ℤ) : ℝ) ^ (2 : ℕ))) (Γ / 2) *
        Real.exp (2 * π * k₀) * r ^ n ≤
        C * Real.rpow 4 Γ * (Real.rpow 2 Γ * ((n : ℝ) + 1) ^ p) * Real.exp (2 * π * k₀) * r ^ n := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow
            (mul_nonneg hC0 (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) Γ).le))
          (Real.exp_pos _).le)
        (pow_nonneg hr_pos.le _)
    linarith [show C * Real.rpow 4 Γ * (Real.rpow 2 Γ * ((n : ℝ) + 1) ^ p) * Real.exp (2 * π * k₀) * r ^ n =
      Kconst * (((n : ℝ) + 1) ^ p * r ^ n) by dsimp only [Kconst]; ring]
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat, ?_⟩
  refine hnat.congr fun n => ?_
  unfold decayKernel
  simp only [Int.cast_neg, neg_sq, abs_neg]

private lemma weighted_unitInterval_decay {m : ℂ → ℂ} {k₀ C : ℝ} (hk₀ : 0 < k₀)
    (hm_an : AnalyticOnNhd ℂ m (strip k₀)) (hm_bdd : ∀ z ∈ strip k₀, ‖m z‖ ≤ C)
    (γMinus γPlus : ℝ) (j n : ℤ) (u : UnweightedL2)
    (hsupp : (u : ℝ → ℂ) =ᵐ[volume] (unitInterval n).indicator (u : ℝ → ℂ)) :
    let hm_cont : Continuous (fun ξ : ℝ => m (ξ : ℂ)) :=
      hm_an.continuousOn.comp_continuous Complex.continuous_ofReal fun ξ => by
        simp only [strip, Set.mem_setOf_eq, ofReal_im, Set.mem_Icc]
        exact ⟨by linarith, hk₀.le⟩
    let hm_bdd' : ∀ ξ : ℝ, ‖m (ξ : ℂ)‖ ≤ C := fun ξ => hm_bdd _ (by
      simp only [strip, Set.mem_setOf_eq, ofReal_im, Set.mem_Icc]
      exact ⟨by linarith, hk₀.le⟩)
    let Mu : UnweightedL2 := multOp hm_cont hm_bdd' u
    eLpNorm ((unitInterval j).indicator (Mu : ℝ → ℂ)) 2 (weightedMeasure γMinus γPlus) ≤
      ENNReal.ofReal (decayKernel k₀ C γMinus γPlus (j - n)) *
        eLpNorm ((unitInterval n).indicator (u : ℝ → ℂ)) 2 (weightedMeasure γMinus γPlus) := by
  intro hm_cont hm_bdd' Mu
  have hC0 : 0 ≤ C := (norm_nonneg (m 0)).trans (hm_bdd' 0)
  have hB0 : 0 ≤ decayKernel k₀ C γMinus γPlus (j - n) :=
    decayKernel_nonneg hC0 γMinus γPlus (j - n)
  let Γ : ℝ := |γMinus| + |γPlus|
  have hΓ0 : 0 ≤ Γ := by positivity
  have hfour : 0 ≤ Real.rpow 4 Γ := (Real.rpow_pos_of_pos (by norm_num) Γ).le
  have hsq_le : eLpNorm ((unitInterval j).indicator (Mu : ℝ → ℂ)) 2 (weightedMeasure γMinus γPlus) ^ 2 ≤
      (ENNReal.ofReal (decayKernel k₀ C γMinus γPlus (j - n)) *
        eLpNorm ((unitInterval n).indicator (u : ℝ → ℂ)) 2 (weightedMeasure γMinus γPlus)) ^ 2 := by
    rw [mul_pow, ← ENNReal.ofReal_pow hB0,
      eLpNorm_two_sq_weighted_restrict γMinus γPlus (Lp.aestronglyMeasurable Mu) (measurableSet_unitInterval j),
      eLpNorm_two_sq_weighted_restrict γMinus γPlus (Lp.aestronglyMeasurable u) (measurableSet_unitInterval n)]
    have hupper_j : ∫⁻ x in unitInterval j, ENNReal.ofReal (weightSq γMinus γPlus x) * ‖Mu x‖ₑ ^ 2 ∂volume ≤
        ENNReal.ofReal (Real.rpow 4 Γ * weightSq γMinus γPlus j) *
          ∫⁻ x in unitInterval j, ‖Mu x‖ₑ ^ 2 ∂volume := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' (measurableSet_unitInterval j) fun x hx => ?_
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (unitInterval_weight_bound γMinus γPlus hx)) _
    have hlower_n : ENNReal.ofReal (weightSq γMinus γPlus n) *
        ∫⁻ x in unitInterval n, ‖u x‖ₑ ^ 2 ∂volume ≤
        ENNReal.ofReal (Real.rpow 4 Γ) *
          ∫⁻ x in unitInterval n, ENNReal.ofReal (weightSq γMinus γPlus x) * ‖u x‖ₑ ^ 2 ∂volume := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' (measurableSet_unitInterval n) fun x hx => ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul hfour]
      apply mul_le_mul_left
      apply ENNReal.ofReal_le_ofReal
      have hn_le := peetre_weightSq γMinus γPlus n x
      have h0 : (n : ℝ) - x ≤ 0 := by linarith only [hx.1]
      have h1 : -1 ≤ (n : ℝ) - x := by linarith only [hx.2]
      have hdist : 2 * (1 + ((n : ℝ) - x) ^ (2 : ℕ)) ≤ 4 := by nlinarith
      exact hn_le.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) hdist hΓ0) (weightSq_pos _ _ _).le)
    have hdecay := unitInterval_decay hk₀ hm_an hm_bdd j n u hsupp
    have hj_vs_n : weightSq γMinus γPlus j ≤
        Real.rpow (2 * (1 + ((j - n : ℤ) : ℝ) ^ (2 : ℕ))) Γ * weightSq γMinus γPlus n := by
      simpa only [Int.cast_sub] using peetre_weightSq γMinus γPlus j n
    have hstep1 : ∫⁻ x in unitInterval j, ENNReal.ofReal (weightSq γMinus γPlus x) * ‖Mu x‖ₑ ^ 2 ∂volume ≤
        ENNReal.ofReal (Real.rpow 4 Γ * Real.rpow (2 * (1 + ((j - n : ℤ) : ℝ) ^ (2 : ℕ))) Γ *
          C ^ (2 : ℕ) * Real.exp (4 * π * k₀) * Real.exp (-(4 * π * k₀ * |((j - n : ℤ) : ℝ)|))) *
          (ENNReal.ofReal (weightSq γMinus γPlus n) * ∫⁻ x in unitInterval n, ‖u x‖ₑ ^ 2 ∂volume) := by
      have h1 := hupper_j.trans (mul_le_mul_right hdecay _)
      have h2 : ENNReal.ofReal (Real.rpow 4 Γ * weightSq γMinus γPlus j) *
          ENNReal.ofReal (C ^ (2 : ℕ) * Real.exp (4 * π * k₀) * Real.exp (-(4 * π * k₀ * |(j - n : ℝ)|))) ≤
          ENNReal.ofReal (Real.rpow 4 Γ * Real.rpow (2 * (1 + ((j - n : ℤ) : ℝ) ^ (2 : ℕ))) Γ *
            C ^ (2 : ℕ) * Real.exp (4 * π * k₀) * Real.exp (-(4 * π * k₀ * |((j - n : ℤ) : ℝ)|))) *
            ENNReal.ofReal (weightSq γMinus γPlus n) := by
        have hfac : 0 ≤ C ^ (2 : ℕ) * Real.exp (4 * π * k₀) * Real.exp (-(4 * π * k₀ * |(j : ℝ) - (n : ℝ)|)) :=
          mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (Real.exp_pos _).le
        rw [← ENNReal.ofReal_mul' hfac, ← ENNReal.ofReal_mul' (weightSq_pos γMinus γPlus n).le]
        apply ENNReal.ofReal_le_ofReal
        have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj_vs_n hfour) hfac
        simp only [Int.cast_sub] at h3 ⊢
        refine (Eq.trans_le ?_ h3).trans_eq ?_ <;> ring
      calc
        ∫⁻ x in unitInterval j, ENNReal.ofReal (weightSq γMinus γPlus x) * ‖Mu x‖ₑ ^ 2 ∂volume
            ≤ (ENNReal.ofReal (Real.rpow 4 Γ * weightSq γMinus γPlus j) *
                ENNReal.ofReal (C ^ (2 : ℕ) * Real.exp (4 * π * k₀) *
                  Real.exp (-(4 * π * k₀ * |(j - n : ℝ)|)))) *
                ∫⁻ x in unitInterval n, ‖u x‖ₑ ^ 2 ∂volume := by
                  simpa only [mul_assoc] using h1
        _ ≤ (ENNReal.ofReal (Real.rpow 4 Γ * Real.rpow (2 * (1 + ((j - n : ℤ) : ℝ) ^ (2 : ℕ))) Γ *
              C ^ (2 : ℕ) * Real.exp (4 * π * k₀) * Real.exp (-(4 * π * k₀ * |((j - n : ℤ) : ℝ)|))) *
              ENNReal.ofReal (weightSq γMinus γPlus n)) *
              ∫⁻ x in unitInterval n, ‖u x‖ₑ ^ 2 ∂volume := mul_le_mul_left h2 _
        _ = _ := by rw [mul_assoc]
    have hstep2 := hstep1.trans (mul_le_mul_right hlower_n _)
    have hBsq : decayKernel k₀ C γMinus γPlus (j - n) ^ (2 : ℕ) =
        Real.rpow 4 Γ * Real.rpow (2 * (1 + ((j - n : ℤ) : ℝ) ^ (2 : ℕ))) Γ *
          C ^ (2 : ℕ) * Real.exp (4 * π * k₀) * Real.exp (-(4 * π * k₀ * |((j - n : ℤ) : ℝ)|)) *
          Real.rpow 4 Γ := by
      unfold decayKernel
      let q : ℝ := 2 * (1 + ((j - n : ℤ) : ℝ) ^ (2 : ℕ))
      have hq : 0 ≤ q := by dsimp only [q]; positivity
      have hpow1 : (q ^ (Γ / 2)) ^ (2 : ℕ) = q ^ Γ := by
        rw [← Real.rpow_two (q ^ (Γ / 2)), ← Real.rpow_mul hq]
        congr 1
        ring
      have hexp1 : Real.exp (2 * π * k₀) ^ (2 : ℕ) = Real.exp (4 * π * k₀) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have hexp2 : Real.exp (-(2 * π * k₀ * |((j - n : ℤ) : ℝ)|)) ^ (2 : ℕ) =
          Real.exp (-(4 * π * k₀ * |((j - n : ℤ) : ℝ)|)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      calc
        (C * Real.rpow 4 Γ * Real.rpow (2 * (1 + ((j - n : ℤ) : ℝ) ^ (2 : ℕ))) (Γ / 2) *
          Real.exp (2 * π * k₀) * Real.exp (-(2 * π * k₀ * |((j - n : ℤ) : ℝ)|))) ^ (2 : ℕ)
            = C ^ (2 : ℕ) * Real.rpow 4 Γ ^ (2 : ℕ) *
                Real.rpow (2 * (1 + ((j - n : ℤ) : ℝ) ^ (2 : ℕ))) (Γ / 2) ^ (2 : ℕ) *
                Real.exp (2 * π * k₀) ^ (2 : ℕ) *
                Real.exp (-(2 * π * k₀ * |((j - n : ℤ) : ℝ)|)) ^ (2 : ℕ) := by
                  simp only [mul_pow]
        _ = _ := by
          change C ^ (2 : ℕ) * Real.rpow 4 Γ ^ (2 : ℕ) * (q ^ (Γ / 2)) ^ (2 : ℕ) *
            Real.exp (2 * π * k₀) ^ (2 : ℕ) *
            Real.exp (-(2 * π * k₀ * |((j - n : ℤ) : ℝ)|)) ^ (2 : ℕ) =
            Real.rpow 4 Γ * q ^ Γ * C ^ (2 : ℕ) * Real.exp (4 * π * k₀) *
              Real.exp (-(4 * π * k₀ * |((j - n : ℤ) : ℝ)|)) * Real.rpow 4 Γ
          rw [hpow1, hexp1, hexp2]
          ring
    rw [hBsq]
    simpa only [← mul_assoc, ← ENNReal.ofReal_mul' hfour] using hstep2
  exact ennreal_le_of_sq_le hsq_le

-- Section 8: Schur test on compactly supported functions and Fatou extension

private lemma iUnion_unitInterval : (⋃ j : ℤ, unitInterval j) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩

private lemma pairwise_disjoint_unitInterval :
    Pairwise (fun i j : ℤ => Disjoint (unitInterval i) (unitInterval j)) := by
  exact pairwise_disjoint_Ico_intCast (α := ℝ)

private lemma ennreal_lt_top_of_sq_lt_top {a : ℝ≥0∞} (h : a ^ 2 < ⊤) : a < ⊤ :=
  (ENNReal.pow_lt_top_iff.mp h).resolve_right two_ne_zero

private lemma weighted_piece_eLpNorm_lt_top (γMinus γPlus : ℝ) (u : UnweightedL2) (n : ℤ) :
    eLpNorm ((unitInterval n).indicator (u : ℝ → ℂ)) 2 (weightedMeasure γMinus γPlus) < ⊤ := by
  apply ennreal_lt_top_of_sq_lt_top
  rw [eLpNorm_two_sq_weighted_restrict γMinus γPlus (Lp.aestronglyMeasurable u)
    (measurableSet_unitInterval n)]
  let b := ENNReal.ofReal (Real.rpow 4 (|γMinus| + |γPlus|) * weightSq γMinus γPlus n)
  have hb : b < ⊤ := ENNReal.ofReal_lt_top
  have hbound : (∫⁻ x in unitInterval n, ENNReal.ofReal (weightSq γMinus γPlus x) * ‖u x‖ₑ ^ 2 ∂volume) ≤
      b * eLpNorm (u : ℝ → ℂ) 2 volume ^ 2 := by
    rw [eLpNorm_two_sq, ← lintegral_const_mul' _ _ hb.ne]
    refine (setLIntegral_mono' (measurableSet_unitInterval n) fun x hx => ?_).trans
      (setLIntegral_le_lintegral _ _)
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (unitInterval_weight_bound γMinus γPlus hx)) _
  exact hbound.trans_lt (ENNReal.mul_lt_top hb (ENNReal.pow_lt_top (Lp.eLpNorm_lt_top u)))

private lemma eLpNorm_indicator_lp_sum_le (γMinus γPlus : ℝ) {s : Set ℝ} (hs : MeasurableSet s)
    (F : Finset ℤ) (w : ℤ → UnweightedL2) :
    eLpNorm (s.indicator ((∑ n ∈ F, w n : UnweightedL2) : ℝ → ℂ)) 2 (weightedMeasure γMinus γPlus) ≤
      ∑ n ∈ F, eLpNorm (s.indicator (w n : ℝ → ℂ)) 2 (weightedMeasure γMinus γPlus) := by
  let g : ℤ → ℝ → ℂ := fun n => s.indicator (w n : ℝ → ℂ)
  have hg (n : ℤ) : AEStronglyMeasurable (g n) (weightedMeasure γMinus γPlus) :=
    (aestronglyMeasurable_weighted_iff γMinus γPlus).mpr ((Lp.aestronglyMeasurable (w n)).indicator hs)
  have hae : s.indicator ((∑ n ∈ F, w n : UnweightedL2) : ℝ → ℂ) =ᵐ[weightedMeasure γMinus γPlus]
      ∑ n ∈ F, g n := by
    apply (aeEq_weighted_iff γMinus γPlus).mpr
    filter_upwards [lp_coeFn_finset_sum F w] with x hx
    rw [Finset.sum_apply]
    by_cases hxs : x ∈ s
    · simp only [g, Set.indicator_of_mem hxs, hx]
    · simp only [g, Set.indicator_of_notMem hxs, Finset.sum_const_zero]
  rw [eLpNorm_congr_ae hae]
  exact eLpNorm_sum_le (f := g) (s := F) (fun n _ => hg n) one_le_two

private lemma sum_reindexed_le_tsum {B : ℤ → ℝ} (hB : ∀ k, 0 ≤ B k) (hBsum : Summable B)
    (F : Finset ℤ) (f : ℤ → ℤ) (hf : Function.Injective f) :
    ∑ n ∈ F, B (f n) ≤ ∑' k, B k := by
  calc
    ∑ n ∈ F, B (f n) = ∑ k ∈ F.image f, B k :=
      (Finset.sum_image hf.injOn).symm
    _ ≤ ∑' k, B k := hBsum.sum_le_tsum _ (fun k _ => hB k)

private lemma finite_schur_sq {B : ℤ → ℝ} (hB : ∀ k, 0 ≤ B k) (hBsum : Summable B)
    (F J : Finset ℤ) (c : ℤ → ℝ) :
    ∑ j ∈ J, (∑ n ∈ F, B (j - n) * c n) ^ (2 : ℕ) ≤
      (∑' k, B k) ^ (2 : ℕ) * ∑ n ∈ F, c n ^ (2 : ℕ) := by
  let S : ℝ := ∑' k, B k
  have hS : 0 ≤ S := tsum_nonneg hB
  have hrow (j : ℤ) : (∑ n ∈ F, B (j - n) * c n) ^ (2 : ℕ) ≤
      S * ∑ n ∈ F, B (j - n) * c n ^ (2 : ℕ) := by
    have hg (n : ℤ) : 0 ≤ B (j - n) * c n ^ (2 : ℕ) := mul_nonneg (hB _) (sq_nonneg _)
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul F
      (r := fun n => B (j - n) * c n) (f := fun n => B (j - n))
      (g := fun n => B (j - n) * c n ^ (2 : ℕ))
      (fun n _ => hB _) (fun n _ => hg n) (fun n _ => by
        change (B (j - n) * c n) ^ (2 : ℕ) ≤ B (j - n) * (B (j - n) * c n ^ (2 : ℕ))
        rw [mul_pow, sq (B (j - n)), mul_assoc])
    exact hcs.trans (mul_le_mul_of_nonneg_right
      (sum_reindexed_le_tsum hB hBsum F (fun n => j - n) (fun a b hab => by
        have h' : j - a = j - b := hab
        omega))
      (Finset.sum_nonneg fun n _ => hg n))
  change _ ≤ S ^ (2 : ℕ) * ∑ n ∈ F, c n ^ (2 : ℕ)
  calc
    _ ≤ ∑ j ∈ J, S * ∑ n ∈ F, B (j - n) * c n ^ (2 : ℕ) :=
      Finset.sum_le_sum fun j _ => hrow j
    _ = S * ∑ j ∈ J, ∑ n ∈ F, B (j - n) * c n ^ (2 : ℕ) :=
      (Finset.mul_sum _ _ _).symm
    _ = S * ∑ n ∈ F, (∑ j ∈ J, B (j - n)) * c n ^ (2 : ℕ) := by
      rw [Finset.sum_comm]
      exact congrArg (S * ·) (Finset.sum_congr rfl fun n _ => (Finset.sum_mul _ _ _).symm)
    _ ≤ S * ∑ n ∈ F, S * c n ^ (2 : ℕ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ =>
        mul_le_mul_of_nonneg_right
          (sum_reindexed_le_tsum hB hBsum J (fun j => j - n) (fun a b hab => by
            have h' : a - n = b - n := hab
            omega))
          (sq_nonneg _)) hS
    _ = _ := by rw [← Finset.mul_sum, ← mul_assoc, ← sq]

private lemma eLpNorm_sq_unitInterval_tsum (f : ℝ → ℂ) (μ : Measure ℝ) :
    eLpNorm f 2 μ ^ 2 = ∑' j : ℤ, eLpNorm ((unitInterval j).indicator f) 2 μ ^ 2 := by
  have h := lintegral_iUnion (μ := μ) measurableSet_unitInterval pairwise_disjoint_unitInterval
    (fun x => ‖f x‖ₑ ^ (2 : ℕ))
  rw [iUnion_unitInterval, Measure.restrict_univ] at h
  rw [eLpNorm_two_sq, h]
  apply tsum_congr
  intro j
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_unitInterval j), eLpNorm_two_sq]

private lemma schur_test_compact {m : ℂ → ℂ} {k₀ C : ℝ} (hk₀ : 0 < k₀)
    (hm_an : AnalyticOnNhd ℂ m (strip k₀)) (hm_bdd : ∀ z ∈ strip k₀, ‖m z‖ ≤ C)
    (γMinus γPlus : ℝ) (N : ℕ) (u : UnweightedL2)
    (hsupp : (u : ℝ → ℂ) =ᵐ[volume] (Set.Ico (-(N : ℝ)) (N : ℝ)).indicator (u : ℝ → ℂ)) :
    let hm_cont : Continuous (fun ξ : ℝ => m (ξ : ℂ)) :=
      hm_an.continuousOn.comp_continuous Complex.continuous_ofReal fun ξ => by
        simp only [strip, Set.mem_setOf_eq, ofReal_im, Set.mem_Icc]
        exact ⟨by linarith, hk₀.le⟩
    let hm_bdd' : ∀ ξ : ℝ, ‖m (ξ : ℂ)‖ ≤ C := fun ξ => hm_bdd _ (by
      simp only [strip, Set.mem_setOf_eq, ofReal_im, Set.mem_Icc]
      exact ⟨by linarith, hk₀.le⟩)
    let Mu : UnweightedL2 := multOp hm_cont hm_bdd' u
    let S : ℝ := ∑' k : ℤ, decayKernel k₀ C γMinus γPlus k
    eLpNorm (Mu : ℝ → ℂ) 2 (weightedMeasure γMinus γPlus) ≤
      ENNReal.ofReal S * eLpNorm (u : ℝ → ℂ) 2 (weightedMeasure γMinus γPlus) := by
  intro hm_cont hm_bdd' Mu S
  have hC0 : 0 ≤ C := (norm_nonneg (m 0)).trans (hm_bdd' 0)
  let B : ℤ → ℝ := decayKernel k₀ C γMinus γPlus
  have hB_nonneg : ∀ k : ℤ, 0 ≤ B k := decayKernel_nonneg hC0 γMinus γPlus
  have hB_sum : Summable B := summable_decayKernel hk₀ hC0 γMinus γPlus
  have hS0 : 0 ≤ S := tsum_nonneg hB_nonneg
  let F : Finset ℤ := Finset.Ico (-(N : ℤ)) (N : ℤ)
  let piece : ℤ → UnweightedL2 := fun n =>
    ((Lp.memLp u).indicator (measurableSet_unitInterval n)).toLp
      ((unitInterval n).indicator (u : ℝ → ℂ))
  have hpiece_ae (n : ℤ) : (piece n : ℝ → ℂ) =ᵐ[volume]
      (unitInterval n).indicator (u : ℝ → ℂ) :=
    ((Lp.memLp u).indicator (measurableSet_unitInterval n)).coeFn_toLp
  have hpiece_supp : ∀ n : ℤ,
      (piece n : ℝ → ℂ) =ᵐ[volume] (unitInterval n).indicator (piece n : ℝ → ℂ) := by
    intro n
    filter_upwards [hpiece_ae n] with x hx
    by_cases hxm : x ∈ unitInterval n
    · simp [hxm]
    · rw [hx, Set.indicator_of_notMem hxm, Set.indicator_of_notMem hxm]
  have hu_eq_sum : u = ∑ n ∈ F, piece n := by
    apply Lp.ext
    have hsum_ae : ((∑ n ∈ F, piece n : UnweightedL2) : ℝ → ℂ) =ᵐ[volume]
        fun x => ∑ n ∈ F, (unitInterval n).indicator (u : ℝ → ℂ) x := by
      have h1 : ((∑ n ∈ F, piece n : UnweightedL2) : ℝ → ℂ) =ᵐ[volume]
          fun x => ∑ n ∈ F, (piece n : ℝ → ℂ) x := lp_coeFn_finset_sum F piece
      filter_upwards [h1, ae_all_iff.mpr hpiece_ae] with x hx hpx
      rw [hx]
      exact Finset.sum_congr rfl fun n _ => hpx n
    filter_upwards [hsupp, hsum_ae] with x hx hsum
    rw [hx, hsum]
    by_cases hI : x ∈ Set.Ico (-(N : ℝ)) (N : ℝ)
    · rw [Set.indicator_of_mem hI]
      have hfl_mem : ⌊x⌋ ∈ F := by
        simp only [F, Finset.mem_Ico]
        exact ⟨Int.le_floor.mpr (by exact_mod_cast hI.1),
          Int.floor_lt.mpr (by exact_mod_cast hI.2)⟩
      rw [Finset.sum_eq_single_of_mem ⌊x⌋ hfl_mem]
      · have hfloor : x ∈ unitInterval ⌊x⌋ := ⟨Int.floor_le x, Int.lt_floor_add_one x⟩
        exact (Set.indicator_of_mem hfloor _).symm
      · intro n _ hne
        have hn : x ∉ unitInterval n := fun hxn => hne (Int.floor_eq_iff.mpr hxn).symm
        exact Set.indicator_of_notMem hn _
    · rw [Set.indicator_of_notMem hI]
      symm
      apply Finset.sum_eq_zero
      intro n hn
      apply Set.indicator_of_notMem
      intro hxn
      apply hI
      simp only [F, Finset.mem_Ico] at hn
      exact ⟨le_trans (by exact_mod_cast hn.1) hxn.1,
        lt_of_lt_of_le hxn.2 (by exact_mod_cast Int.add_one_le_of_lt hn.2)⟩
  let w : ℤ → UnweightedL2 := fun n => multOp hm_cont hm_bdd' (piece n)
  have hMu_eq_sum : Mu = ∑ n ∈ F, w n := by
    change multOp hm_cont hm_bdd' u = _
    rw [hu_eq_sum, map_sum]
  let μ := weightedMeasure γMinus γPlus
  let a : ℤ → ℝ≥0∞ := fun n => eLpNorm ((unitInterval n).indicator (u : ℝ → ℂ)) 2 μ
  let c : ℤ → ℝ := fun n => (a n).toReal
  have ha_ne_top (n : ℤ) : a n ≠ ⊤ := (weighted_piece_eLpNorm_lt_top γMinus γPlus u n).ne
  have hpiece_norm (n : ℤ) : eLpNorm ((unitInterval n).indicator (piece n : ℝ → ℂ)) 2 μ = a n := by
    apply eLpNorm_congr_ae
    apply (aeEq_weighted_iff γMinus γPlus).mpr
    filter_upwards [hpiece_ae n] with x hx
    by_cases hxn : x ∈ unitInterval n
    · simp only [Set.indicator_of_mem hxn] at hx ⊢
      exact hx
    · simp only [Set.indicator_of_notMem hxn]
  let b : ℤ → ℝ≥0∞ := fun j => eLpNorm ((unitInterval j).indicator (Mu : ℝ → ℂ)) 2 μ
  have hconv_nonneg (j : ℤ) : 0 ≤ ∑ n ∈ F, B (j - n) * c n :=
    Finset.sum_nonneg fun n _ => mul_nonneg (hB_nonneg (j - n)) ENNReal.toReal_nonneg
  have hb_le (j : ℤ) : b j ≤ ENNReal.ofReal (∑ n ∈ F, B (j - n) * c n) := by
    have htri : b j ≤ ∑ n ∈ F, eLpNorm ((unitInterval j).indicator (w n : ℝ → ℂ)) 2 μ := by
      dsimp only [b]
      rw [hMu_eq_sum]
      exact eLpNorm_indicator_lp_sum_le γMinus γPlus (measurableSet_unitInterval j) F w
    have hdec (n : ℤ) : eLpNorm ((unitInterval j).indicator (w n : ℝ → ℂ)) 2 μ ≤
        ENNReal.ofReal (B (j - n)) * a n := by
      rw [← hpiece_norm n]
      exact weighted_unitInterval_decay hk₀ hm_an hm_bdd γMinus γPlus j n (piece n) (hpiece_supp n)
    calc
      b j ≤ ∑ n ∈ F, ENNReal.ofReal (B (j - n)) * a n :=
        htri.trans (Finset.sum_le_sum fun n _ => hdec n)
      _ = ∑ n ∈ F, ENNReal.ofReal (B (j - n) * c n) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [ENNReal.ofReal_mul (hB_nonneg (j - n)), show c n = (a n).toReal from rfl,
          ENNReal.ofReal_toReal (ha_ne_top n)]
      _ = _ := (ENNReal.ofReal_sum_of_nonneg fun n _ =>
        mul_nonneg (hB_nonneg _) ENNReal.toReal_nonneg).symm
  have hfin_bound (J : Finset ℤ) : ∑ j ∈ J, b j ^ (2 : ℕ) ≤
      ENNReal.ofReal (S ^ (2 : ℕ) * ∑ n ∈ F, c n ^ (2 : ℕ)) := by
    calc
      _ ≤ ∑ j ∈ J, ENNReal.ofReal ((∑ n ∈ F, B (j - n) * c n) ^ (2 : ℕ)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [ENNReal.ofReal_pow (hconv_nonneg j)]
        exact pow_le_pow_left' (hb_le j) 2
      _ = ENNReal.ofReal (∑ j ∈ J, (∑ n ∈ F, B (j - n) * c n) ^ (2 : ℕ)) :=
        (ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (finite_schur_sq hB_nonneg hB_sum F J c)
  have hc_bound : ENNReal.ofReal (∑ n ∈ F, c n ^ (2 : ℕ)) ≤ eLpNorm (u : ℝ → ℂ) 2 μ ^ 2 := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), eLpNorm_sq_unitInterval_tsum]
    calc
      _ = ∑ n ∈ F, a n ^ (2 : ℕ) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [show c n = (a n).toReal from rfl, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (ha_ne_top n)]
      _ ≤ _ := ENNReal.sum_le_tsum F
  apply ennreal_le_of_sq_le
  rw [eLpNorm_sq_unitInterval_tsum (Mu : ℝ → ℂ), mul_pow, ← ENNReal.ofReal_pow hS0]
  calc
    (∑' j, b j ^ (2 : ℕ)) ≤ ENNReal.ofReal (S ^ (2 : ℕ) * ∑ n ∈ F, c n ^ (2 : ℕ)) :=
      ENNReal.summable.tsum_le_of_sum_le hfin_bound
    _ = ENNReal.ofReal (S ^ (2 : ℕ)) * ENNReal.ofReal (∑ n ∈ F, c n ^ (2 : ℕ)) :=
      ENNReal.ofReal_mul (sq_nonneg S)
    _ ≤ _ := mul_le_mul_right hc_bound _

private lemma tendsto_cutoff_Lp {μ : Measure ℝ} (u : Lp ℂ 2 μ) :
    Tendsto (fun N : ℕ =>
      ((Lp.memLp u).indicator (measurableSet_Ico (a := -(N : ℝ)) (b := (N : ℝ)))).toLp
        ((Set.Ico (-(N : ℝ)) (N : ℝ)).indicator (u : ℝ → ℂ))) atTop (𝓝 u) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have hsq : Tendsto (fun N : ℕ =>
      ∫⁻ x, ‖((Set.Ico (-(N : ℝ)) (N : ℝ)).indicator (u : ℝ → ℂ) x - u x)‖ₑ ^ 2 ∂μ)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ≥0∞) = ∫⁻ _ : ℝ, (0 : ℝ≥0∞) ∂μ := by simp
    rw [h0]
    refine tendsto_lintegral_of_dominated_convergence' (fun x => ‖u x‖ₑ ^ 2) ?_ ?_ ?_ ?_
    · intro N
      exact (((Lp.aestronglyMeasurable u).indicator measurableSet_Ico).sub
        (Lp.aestronglyMeasurable u)).enorm.pow_const (2 : ℕ)
    · intro N
      filter_upwards with x
      by_cases hx : x ∈ Set.Ico (-(N : ℝ)) (N : ℝ)
      · simp [hx]
      · simp [hx]
    · rw [← eLpNorm_two_sq]
      exact ENNReal.pow_ne_top (Lp.eLpNorm_ne_top u)
    · filter_upwards with x
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt |x|
      refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN => ?_
      have hx : x ∈ Set.Ico (-(N : ℝ)) (N : ℝ) := by
        have hlt : |x| < (N : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hN)
        exact ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
      simp [hx]
  have hnorm : Tendsto (fun N : ℕ =>
      eLpNorm (fun x => (Set.Ico (-(N : ℝ)) (N : ℝ)).indicator (u : ℝ → ℂ) x - u x) 2 μ)
      atTop (𝓝 0) := by
    have hrpow := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0
    have h0' : (0 : ℝ≥0∞) ^ (1 / 2 : ℝ) = 0 := by norm_num
    rw [h0'] at hrpow
    refine (hrpow.comp hsq).congr fun N => ?_
    dsimp only [Function.comp_apply]
    rw [← eLpNorm_two_sq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  refine hnorm.congr fun N => ?_
  apply eLpNorm_congr_ae
  filter_upwards [((Lp.memLp u).indicator
    (measurableSet_Ico (a := -(N : ℝ)) (b := (N : ℝ)))).coeFn_toLp] with x hx
  exact congrArg (fun z : ℂ => z - u x) hx.symm

private lemma weighted_bound_of_strip_analytic {m : ℂ → ℂ} {k₀ C : ℝ} (hk₀ : 0 < k₀)
    (hm_an : AnalyticOnNhd ℂ m (strip k₀)) (hm_bdd : ∀ z ∈ strip k₀, ‖m z‖ ≤ C)
    (γMinus γPlus : ℝ) :
    let hm_cont : Continuous (fun ξ : ℝ => m (ξ : ℂ)) :=
      hm_an.continuousOn.comp_continuous Complex.continuous_ofReal fun ξ => by
        simp only [strip, Set.mem_setOf_eq, ofReal_im, Set.mem_Icc]
        exact ⟨by linarith, hk₀.le⟩
    let hm_bdd' : ∀ ξ : ℝ, ‖m (ξ : ℂ)‖ ≤ C := fun ξ => hm_bdd _ (by
      simp only [strip, Set.mem_setOf_eq, ofReal_im, Set.mem_Icc]
      exact ⟨by linarith, hk₀.le⟩)
    ∃ S : ℝ, 0 ≤ S ∧ ∀ u : UnweightedL2, MemLp (u : ℝ → ℂ) 2 (weightedMeasure γMinus γPlus) →
      MemLp ((multOp hm_cont hm_bdd' u : UnweightedL2) : ℝ → ℂ) 2 (weightedMeasure γMinus γPlus) ∧
      eLpNorm ((multOp hm_cont hm_bdd' u : UnweightedL2) : ℝ → ℂ) 2 (weightedMeasure γMinus γPlus) ≤
        ENNReal.ofReal S * eLpNorm (u : ℝ → ℂ) 2 (weightedMeasure γMinus γPlus) := by
  intro hm_cont hm_bdd'
  have hC0 : 0 ≤ C := (norm_nonneg (m 0)).trans (hm_bdd' 0)
  let S : ℝ := ∑' k : ℤ, decayKernel k₀ C γMinus γPlus k
  have hS0 : 0 ≤ S := tsum_nonneg (decayKernel_nonneg hC0 γMinus γPlus)
  refine ⟨S, hS0, fun u hu_w => ?_⟩
  let uN : ℕ → UnweightedL2 := fun N =>
    ((Lp.memLp u).indicator (measurableSet_Ico (a := -(N : ℝ)) (b := (N : ℝ)))).toLp
      ((Set.Ico (-(N : ℝ)) (N : ℝ)).indicator (u : ℝ → ℂ))
  have huN_tendsto : Tendsto uN atTop (𝓝 u) := tendsto_cutoff_Lp u
  have hMuN_tendsto : Tendsto (fun N => multOp hm_cont hm_bdd' (uN N)) atTop
      (𝓝 (multOp hm_cont hm_bdd' u)) :=
    ((multOp hm_cont hm_bdd').continuous.tendsto u).comp huN_tendsto
  obtain ⟨φ, -, hφ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hMuN_tendsto).exists_seq_tendsto_ae
  have hbound_k : ∀ k : ℕ,
      eLpNorm ((multOp hm_cont hm_bdd' (uN (φ k)) : UnweightedL2) : ℝ → ℂ) 2 (weightedMeasure γMinus γPlus) ≤
        ENNReal.ofReal S * eLpNorm (u : ℝ → ℂ) 2 (weightedMeasure γMinus γPlus) := by
    intro k
    have hsupp_k : (uN (φ k) : ℝ → ℂ) =ᵐ[volume]
        (Set.Ico (-(φ k : ℝ)) (φ k : ℝ)).indicator (uN (φ k) : ℝ → ℂ) := by
      filter_upwards [((Lp.memLp u).indicator
        (measurableSet_Ico (a := -(φ k : ℝ)) (b := (φ k : ℝ)))).coeFn_toLp] with x hx
      by_cases hI : x ∈ Set.Ico (-(φ k : ℝ)) (φ k : ℝ)
      · simp [hI]
      · rw [hx, Set.indicator_of_notMem hI, Set.indicator_of_notMem hI]
    have h1 := schur_test_compact hk₀ hm_an hm_bdd γMinus γPlus (φ k) (uN (φ k)) hsupp_k
    have h2 : eLpNorm (uN (φ k) : ℝ → ℂ) 2 (weightedMeasure γMinus γPlus) ≤
        eLpNorm (u : ℝ → ℂ) 2 (weightedMeasure γMinus γPlus) := by
      have hae : (uN (φ k) : ℝ → ℂ) =ᵐ[weightedMeasure γMinus γPlus]
          (Set.Ico (-(φ k : ℝ)) (φ k : ℝ)).indicator (u : ℝ → ℂ) :=
        (aeEq_weighted_iff γMinus γPlus).mpr
          ((Lp.memLp u).indicator measurableSet_Ico).coeFn_toLp
      rw [eLpNorm_congr_ae hae]
      exact eLpNorm_indicator_le _
    exact h1.trans (mul_le_mul_right h2 _)
  have hsq_fatou : eLpNorm ((multOp hm_cont hm_bdd' u : UnweightedL2) : ℝ → ℂ) 2 (weightedMeasure γMinus γPlus) ^ 2 ≤
      (ENNReal.ofReal S * eLpNorm (u : ℝ → ℂ) 2 (weightedMeasure γMinus γPlus)) ^ 2 := by
    rw [eLpNorm_two_sq]
    have hliminf_eq : ∫⁻ x, ‖(multOp hm_cont hm_bdd' u : UnweightedL2) x‖ₑ ^ 2 ∂weightedMeasure γMinus γPlus =
        ∫⁻ x, liminf (fun k => ‖(multOp hm_cont hm_bdd' (uN (φ k)) : UnweightedL2) x‖ₑ ^ 2) atTop
          ∂weightedMeasure γMinus γPlus := by
      apply lintegral_congr_ae
      filter_upwards [(ae_weighted_iff γMinus γPlus).mpr hφ_ae] with x hx
      have hcont : Continuous (fun z : ℂ => ‖z‖ₑ ^ 2) := by fun_prop
      exact ((hcont.tendsto _).comp hx).liminf_eq.symm
    rw [hliminf_eq]
    calc
      ∫⁻ x, liminf (fun k => ‖(multOp hm_cont hm_bdd' (uN (φ k)) : UnweightedL2) x‖ₑ ^ 2) atTop
          ∂weightedMeasure γMinus γPlus
          ≤ liminf (fun k => ∫⁻ x, ‖(multOp hm_cont hm_bdd' (uN (φ k)) : UnweightedL2) x‖ₑ ^ 2
              ∂weightedMeasure γMinus γPlus) atTop :=
            lintegral_liminf_le' fun k =>
              ((aestronglyMeasurable_weighted_iff γMinus γPlus).mpr
                (Lp.aestronglyMeasurable _)).enorm.pow_const (2 : ℕ)
      _ ≤ (ENNReal.ofReal S * eLpNorm (u : ℝ → ℂ) 2 (weightedMeasure γMinus γPlus)) ^ 2 := by
            refine liminf_le_of_frequently_le' (Eventually.frequently (Eventually.of_forall fun k => ?_))
            rw [← eLpNorm_two_sq]
            exact pow_le_pow_left' (hbound_k k) 2
  have heLp_le : eLpNorm ((multOp hm_cont hm_bdd' u : UnweightedL2) : ℝ → ℂ) 2 (weightedMeasure γMinus γPlus) ≤
      ENNReal.ofReal S * eLpNorm (u : ℝ → ℂ) 2 (weightedMeasure γMinus γPlus) :=
    ennreal_le_of_sq_le hsq_fatou
  refine ⟨⟨(aestronglyMeasurable_weighted_iff γMinus γPlus).mpr (Lp.aestronglyMeasurable _), ?_⟩, heLp_le⟩
  exact heLp_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu_w.eLpNorm_lt_top)

-- Section 9: Dense subspace D = L²(ℝ) ∩ L²(μ) and extension of the equivalence

private def InterSpace (γMinus γPlus : ℝ) : Submodule ℂ UnweightedL2 where
  carrier := {u : UnweightedL2 | MemLp (u : ℝ → ℂ) 2 (weightedMeasure γMinus γPlus)}
  add_mem' := fun {u₁ u₂} h₁ h₂ =>
    (h₁.add h₂).ae_eq ((aeEq_weighted_iff γMinus γPlus).mpr (Lp.coeFn_add u₁ u₂).symm)
  zero_mem' :=
    (MemLp.zero (p := 2) (μ := weightedMeasure γMinus γPlus)).ae_eq
      ((aeEq_weighted_iff γMinus γPlus).mpr (Lp.coeFn_zero ℂ 2 volume).symm)
  smul_mem' := fun c {u} hu =>
    (hu.const_smul c).ae_eq ((aeEq_weighted_iff γMinus γPlus).mpr (Lp.coeFn_smul c u).symm)

private def interToWeighted (γMinus γPlus : ℝ) :
    InterSpace γMinus γPlus →ₗ[ℂ] WeightedL2 γMinus γPlus where
  toFun u := u.2.toLp (u.1 : ℝ → ℂ)
  map_add' u₁ u₂ := by
    apply Lp.ext
    filter_upwards [(u₁ + u₂).2.coeFn_toLp,
      Lp.coeFn_add (u₁.2.toLp _) (u₂.2.toLp _),
      u₁.2.coeFn_toLp, u₂.2.coeFn_toLp,
      (aeEq_weighted_iff γMinus γPlus).mpr (Lp.coeFn_add u₁.1 u₂.1)] with x h1 h2 h3 h4 h5
    simp only [Pi.add_apply] at h2 h5 ⊢
    rw [h1, h2, h3, h4]
    exact h5
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(c • u).2.coeFn_toLp,
      Lp.coeFn_smul c (u.2.toLp _), u.2.coeFn_toLp,
      (aeEq_weighted_iff γMinus γPlus).mpr (Lp.coeFn_smul c u.1)] with x h1 h2 h3 h4
    simp only [RingHom.id_apply, Pi.smul_apply] at h2 h4 ⊢
    rw [h1, h2, h3]
    exact h4

private lemma denseRange_interToWeighted (γMinus γPlus : ℝ) :
    DenseRange (interToWeighted γMinus γPlus) := by
  intro v
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hlim : Tendsto (fun N : ℕ =>
      ((Lp.memLp v).indicator (measurableSet_Ico (a := -(N : ℝ)) (b := (N : ℝ)))).toLp
        ((Set.Ico (-(N : ℝ)) (N : ℝ)).indicator (v : ℝ → ℂ))) atTop (𝓝 v) :=
    tendsto_cutoff_Lp v
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim ε hε)
  specialize hN N le_rfl
  let fN : ℝ → ℂ := (Set.Ico (-(N : ℝ)) (N : ℝ)).indicator (v : ℝ → ℂ)
  have hfN_w : MemLp fN 2 (weightedMeasure γMinus γPlus) :=
    (Lp.memLp v).indicator measurableSet_Ico
  have hfN_unw : MemLp fN 2 volume := by
    refine ⟨((aestronglyMeasurable_weighted_iff γMinus γPlus).mp hfN_w.aestronglyMeasurable), ?_⟩
    apply ennreal_lt_top_of_sq_lt_top
    rw [eLpNorm_two_sq]
    let Γ : ℝ := |γMinus| + |γPlus|
    let cN : ℝ := Real.rpow (1 + (N : ℝ) ^ (2 : ℕ)) Γ
    have hcN_pos : 0 < cN := Real.rpow_pos_of_pos (by positivity) _
    have hle : ∫⁻ x, ‖fN x‖ₑ ^ 2 ∂volume ≤
        ENNReal.ofReal cN * eLpNorm fN 2 (weightedMeasure γMinus γPlus) ^ 2 := by
      rw [eLpNorm_two_sq_weighted γMinus γPlus
        ((aestronglyMeasurable_weighted_iff γMinus γPlus).mp hfN_w.aestronglyMeasurable),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono
      intro x
      dsimp only
      by_cases hx : x ∈ Set.Ico (-(N : ℝ)) (N : ℝ)
      · rw [← mul_assoc, ← ENNReal.ofReal_mul hcN_pos.le]
        have h1le : 1 ≤ cN * weightSq γMinus γPlus x := by
          have hxsq : 1 + x ^ (2 : ℕ) ≤ 1 + (N : ℝ) ^ (2 : ℕ) := by
            have hsq := sq_le_sq' hx.1 hx.2.le
            linarith only [hsq]
          have hbase1 : 1 ≤ 1 + (N : ℝ) ^ (2 : ℕ) := by nlinarith [sq_nonneg (N : ℝ)]
          unfold weightSq
          split_ifs with hlt
          · have hinv : Real.rpow (1 + x ^ (2 : ℕ)) (-γMinus) ≤ cN :=
              (Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg x]) (neg_le_abs γMinus)).trans
                ((Real.rpow_le_rpow (by positivity) hxsq (abs_nonneg _)).trans
                  (Real.rpow_le_rpow_of_exponent_le hbase1 (le_add_of_nonneg_right (abs_nonneg _))))
            have hp := Real.rpow_pos_of_pos (by positivity : 0 < 1 + x ^ (2 : ℕ)) γMinus
            have hmul := mul_le_mul_of_nonneg_right hinv hp.le
            change (1 + x ^ (2 : ℕ)) ^ (-γMinus) * (1 + x ^ (2 : ℕ)) ^ γMinus ≤
              cN * (1 + x ^ (2 : ℕ)) ^ γMinus at hmul
            rw [← Real.rpow_add (by positivity : 0 < 1 + x ^ (2 : ℕ)),
              neg_add_cancel, Real.rpow_zero] at hmul
            exact hmul
          · have hinv : Real.rpow (1 + x ^ (2 : ℕ)) (-γPlus) ≤ cN :=
              (Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg x]) (neg_le_abs γPlus)).trans
                ((Real.rpow_le_rpow (by positivity) hxsq (abs_nonneg _)).trans
                  (Real.rpow_le_rpow_of_exponent_le hbase1 (le_add_of_nonneg_left (abs_nonneg _))))
            have hp := Real.rpow_pos_of_pos (by positivity : 0 < 1 + x ^ (2 : ℕ)) γPlus
            have hmul := mul_le_mul_of_nonneg_right hinv hp.le
            change (1 + x ^ (2 : ℕ)) ^ (-γPlus) * (1 + x ^ (2 : ℕ)) ^ γPlus ≤
              cN * (1 + x ^ (2 : ℕ)) ^ γPlus at hmul
            rw [← Real.rpow_add (by positivity : 0 < 1 + x ^ (2 : ℕ)),
              neg_add_cancel, Real.rpow_zero] at hmul
            exact hmul
        calc
          ‖fN x‖ₑ ^ 2 = 1 * ‖fN x‖ₑ ^ 2 := (one_mul _).symm
          _ ≤ ENNReal.ofReal (cN * weightSq γMinus γPlus x) * ‖fN x‖ₑ ^ 2 :=
            mul_le_mul_left (ENNReal.one_le_ofReal.mpr h1le) _
      · simp [fN, hx]
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.pow_lt_top hfN_w.eLpNorm_lt_top))
  let uN : UnweightedL2 := hfN_unw.toLp fN
  have huN_w : MemLp (uN : ℝ → ℂ) 2 (weightedMeasure γMinus γPlus) :=
    hfN_w.ae_eq ((aeEq_weighted_iff γMinus γPlus).mpr hfN_unw.coeFn_toLp.symm)
  let xN : InterSpace γMinus γPlus := ⟨uN, huN_w⟩
  refine ⟨interToWeighted γMinus γPlus xN, ⟨xN, rfl⟩, ?_⟩
  have heq : interToWeighted γMinus γPlus xN = hfN_w.toLp fN := by
    apply Lp.ext
    filter_upwards [huN_w.coeFn_toLp, hfN_w.coeFn_toLp,
      (aeEq_weighted_iff γMinus γPlus).mpr hfN_unw.coeFn_toLp] with x h1 h2 h3
    change (huN_w.toLp (uN : ℝ → ℂ)) x = (hfN_w.toLp fN) x
    exact h1.trans (h3.trans h2.symm)
  rw [heq, dist_comm]
  exact hN

-- Section 10: Main theorem

private theorem main_proof : type_of% @OMA.S_mo_229789.main := by
  intro M m hM ⟨k₀, hk₀, hm_an, hminv_an, C, D, hCD⟩ γMinus γPlus
  have hm_bdd : ∀ z ∈ strip k₀, ‖m z‖ ≤ C := fun z hz => (hCD z hz).2.1
  have hminv_bdd : ∀ z ∈ strip k₀, ‖(m z)⁻¹‖ ≤ D := fun z hz => (hCD z hz).2.2
  have hm_ne : ∀ z ∈ strip k₀, m z ≠ 0 := fun z hz => (hCD z hz).1
  have hm_cont : Continuous (fun ξ : ℝ => m (ξ : ℂ)) :=
    hm_an.continuousOn.comp_continuous Complex.continuous_ofReal fun ξ => by
      simp only [strip, Set.mem_setOf_eq, ofReal_im, Set.mem_Icc]
      exact ⟨by linarith, hk₀.le⟩
  have hminv_cont : Continuous (fun ξ : ℝ => (m (ξ : ℂ))⁻¹) :=
    hminv_an.continuousOn.comp_continuous Complex.continuous_ofReal fun ξ => by
      simp only [strip, Set.mem_setOf_eq, ofReal_im, Set.mem_Icc]
      exact ⟨by linarith, hk₀.le⟩
  have hm_bdd' : ∀ ξ : ℝ, ‖m (ξ : ℂ)‖ ≤ C := fun ξ => hm_bdd _ (by
    simp only [strip, Set.mem_setOf_eq, ofReal_im, Set.mem_Icc]
    exact ⟨by linarith, hk₀.le⟩)
  have hminv_bdd' : ∀ ξ : ℝ, ‖(m (ξ : ℂ))⁻¹‖ ≤ D := fun ξ => hminv_bdd _ (by
    simp only [strip, Set.mem_setOf_eq, ofReal_im, Set.mem_Icc]
    exact ⟨by linarith, hk₀.le⟩)
  obtain ⟨S₁, hS₁0, hS₁⟩ := weighted_bound_of_strip_analytic hk₀ hm_an hm_bdd γMinus γPlus
  obtain ⟨S₂, hS₂0, hS₂⟩ := weighted_bound_of_strip_analytic hk₀ hminv_an hminv_bdd γMinus γPlus
  let f : InterSpace γMinus γPlus ≃ₗ[ℂ] InterSpace γMinus γPlus :=
    { toFun := fun u => ⟨multOp hm_cont hm_bdd' u.1, (hS₁ u.1 u.2).1⟩
      map_add' := fun u₁ u₂ => Subtype.ext ((multOp hm_cont hm_bdd').map_add u₁.1 u₂.1)
      map_smul' := fun c u => Subtype.ext ((multOp hm_cont hm_bdd').map_smul c u.1)
      invFun := fun u => ⟨multOp hminv_cont hminv_bdd' u.1, (hS₂ u.1 u.2).1⟩
      left_inv := fun u => Subtype.ext (multOp_comp_inv hminv_cont hm_cont hminv_bdd' hm_bdd'
        (fun ξ => inv_mul_cancel₀ (hm_ne _ (by
          simp only [strip, Set.mem_setOf_eq, ofReal_im, Set.mem_Icc]
          exact ⟨by linarith, hk₀.le⟩))) u.1)
      right_inv := fun u => Subtype.ext (multOp_comp_inv hm_cont hminv_cont hm_bdd' hminv_bdd'
        (fun ξ => mul_inv_cancel₀ (hm_ne _ (by
          simp only [strip, Set.mem_setOf_eq, ofReal_im, Set.mem_Icc]
          exact ⟨by linarith, hk₀.le⟩))) u.1) }
  let e : InterSpace γMinus γPlus →ₗ[ℂ] WeightedL2 γMinus γPlus := interToWeighted γMinus γPlus
  have hdense : DenseRange e := denseRange_interToWeighted γMinus γPlus
  have hnorm₁ : ∃ K, ∀ u : InterSpace γMinus γPlus, ‖e (f u)‖ ≤ K * ‖e u‖ := by
    refine ⟨S₁, fun u => ?_⟩
    change ‖(f u).2.toLp ((f u).1 : ℝ → ℂ)‖ ≤ S₁ * ‖u.2.toLp (u.1 : ℝ → ℂ)‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (f u).2.coeFn_toLp, eLpNorm_congr_ae u.2.coeFn_toLp]
    calc
      (eLpNorm ((f u).1 : ℝ → ℂ) 2 (weightedMeasure γMinus γPlus)).toReal
          ≤ (ENNReal.ofReal S₁ * eLpNorm (u.1 : ℝ → ℂ) 2 (weightedMeasure γMinus γPlus)).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top u.2.eLpNorm_lt_top.ne)
              (hS₁ u.1 u.2).2
      _ = S₁ * (eLpNorm (u.1 : ℝ → ℂ) 2 (weightedMeasure γMinus γPlus)).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hS₁0]
  have hnorm₂ : ∃ K, ∀ u : InterSpace γMinus γPlus, ‖e (f.symm u)‖ ≤ K * ‖e u‖ := by
    refine ⟨S₂, fun u => ?_⟩
    change ‖(f.symm u).2.toLp ((f.symm u).1 : ℝ → ℂ)‖ ≤ S₂ * ‖u.2.toLp (u.1 : ℝ → ℂ)‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (f.symm u).2.coeFn_toLp, eLpNorm_congr_ae u.2.coeFn_toLp]
    calc
      (eLpNorm ((f.symm u).1 : ℝ → ℂ) 2 (weightedMeasure γMinus γPlus)).toReal
          ≤ (ENNReal.ofReal S₂ * eLpNorm (u.1 : ℝ → ℂ) 2 (weightedMeasure γMinus γPlus)).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top u.2.eLpNorm_lt_top.ne)
              (hS₂ u.1 u.2).2
      _ = S₂ * (eLpNorm (u.1 : ℝ → ℂ) 2 (weightedMeasure γMinus γPlus)).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hS₂0]
  let T : WeightedL2 γMinus γPlus ≃L[ℂ] WeightedL2 γMinus γPlus :=
    f.extend e e hdense hnorm₁ hdense hnorm₂
  refine ⟨T, fun u v huv => ?_⟩
  have hu_w : MemLp (u : ℝ → ℂ) 2 (weightedMeasure γMinus γPlus) :=
    (Lp.memLp v).ae_eq ((aeEq_weighted_iff γMinus γPlus).mpr huv.symm)
  let x : InterSpace γMinus γPlus := ⟨u, hu_w⟩
  have hex : e x = v := by
    apply Lp.ext
    exact hu_w.coeFn_toLp.trans ((aeEq_weighted_iff γMinus γPlus).mpr huv)
  have hTv : T v = e (f x) := by
    rw [← hex]
    exact f.extend_eq e e hdense hnorm₁ hdense hnorm₂ x
  have hMu : M u = (f x).1 := multOp_eq_of_fourier_ae hm_cont hm_bdd' hM u
  rw [hTv, hMu]
  exact ((aeEq_weighted_iff γMinus γPlus).mp (f x).2.coeFn_toLp).symm

end OMA.S_mo_229789_Proof

theorem OMA.solution : type_of% @OMA.S_mo_229789.main :=
  OMA.S_mo_229789_Proof.main_proof

