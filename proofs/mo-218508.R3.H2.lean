import OMAReductions.R_mo_218508_R3

-- Step mo-218508.R3.H2: hypothesis H2 of reduction mo-218508.R3
-- Credit: @para1lel

open Set Real MeasureTheory Filter Topology FourierTransform ComplexInnerProductSpace
open scoped ENNReal ComplexConjugate SchwartzMap

namespace OMA_mo_218508_R3_H2

private lemma integrable_of_bounded_Icc {u : ℝ → ℝ} {M C : ℝ} (_hM : 0 ≤ M) (_hC : 0 ≤ C)
    (hm : Measurable u) (hbd : ∀ x, |u x| ≤ C) (hsupp : ∀ x, x ∉ Icc (-M) M → u x = 0) :
    Integrable u volume := by
  have hdom : Integrable ((Icc (-M) M).indicator (fun _ => C)) volume :=
    (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  refine hdom.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  by_cases hx : x ∈ Icc (-M) M
  · simp [indicator_of_mem hx, hbd x]
  · simp [indicator_of_notMem hx, hsupp x hx]

private lemma memLp_two_of_bounded_Icc {u : ℝ → ℝ} {M C : ℝ} (_hM : 0 ≤ M) (hC : 0 ≤ C)
    (hm : Measurable u) (hbd : ∀ x, |u x| ≤ C) (hsupp : ∀ x, x ∉ Icc (-M) M → u x = 0) :
    MemLp (fun x : ℝ => Complex.ofReal (u x)) 2 volume := by
  have hdom : MemLp ((Icc (-M) M).indicator (fun _ => Complex.ofReal C)) 2 volume :=
    memLp_indicator_const 2 measurableSet_Icc (Complex.ofReal C)
      (Or.inr (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
  refine hdom.mono (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Icc (-M) M
  · simp [indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC, hbd x]
  · simp [indicator_of_notMem hx, hsupp x hx]

private lemma integrable_complex_of_real {u : ℝ → ℝ} (hu : Integrable u volume) :
    Integrable (fun x : ℝ => Complex.ofReal (u x)) volume :=
  Complex.ofRealCLM.integrable_comp hu

private lemma fourier_L1_ae_eq_L2 {f : ℝ → ℂ} (hf1 : Integrable f volume)
    (hf2 : MemLp f 2 volume) :
    𝓕 f =ᵐ[volume] ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : ℝ → ℂ) := by
  have hF1_cont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf1
  have hF1_loc : LocallyIntegrable (𝓕 f) volume := hF1_cont.locallyIntegrable
  have hF2_loc : LocallyIntegrable ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : ℝ → ℂ) volume :=
    (Lp.memLp (𝓕 (hf2.toLp f) : Lp ℂ 2 volume)).locallyIntegrable one_le_two
  refine ae_eq_of_integral_contDiff_smul_eq hF1_loc hF2_loc fun φ hφ_diff hφ_cs => ?_
  let φC : ℝ → ℂ := fun x => Complex.ofReal (φ x)
  have hφC_diff := Complex.ofRealCLM.contDiff.comp hφ_diff
  have hφC_cs : HasCompactSupport φC := hφ_cs.comp_left Complex.ofReal_zero
  let ψ : 𝓢(ℝ, ℂ) := hφC_cs.toSchwartzMap hφC_diff
  have hψ_apply : ∀ x, ψ x = Complex.ofReal (φ x) := fun _ => rfl
  have hL : (∫ ξ : ℝ, φ ξ • 𝓕 f ξ) = ∫ x : ℝ, (𝓕 φC x) * f x := by
    have hswap := VectorFourier.integral_fourierIntegral_smul_eq_flip (e := Real.fourierChar)
      (L := innerₗ ℝ) (μ := volume) (ν := volume) Real.continuous_fourierChar
      continuous_inner hf1 ψ.integrable
    have hL1 : (∫ ξ : ℝ, φ ξ • 𝓕 f ξ) =
        ∫ ξ : ℝ, VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) f ξ • ψ ξ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      change φ ξ • 𝓕 f ξ = 𝓕 f ξ • ψ ξ
      simp [hψ_apply, Complex.real_smul, smul_eq_mul, mul_comm]
    have hflip : (innerₗ ℝ).flip = innerₗ ℝ := by
      ext; simp [innerₗ]
    rw [hL1, hswap]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    have heqF : VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ).flip (⇑ψ) x =
        𝓕 φC x := by
      rw [hflip]
      rfl
    rw [heqF, smul_eq_mul, mul_comm]
  have hR : (∫ ξ : ℝ, φ ξ • ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : ℝ → ℂ) ξ) =
      ∫ x : ℝ, (𝓕 φC x) * f x := by
    have h1 : (∫ ξ : ℝ, φ ξ • ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : ℝ → ℂ) ξ) =
        ⟪ψ.toLp 2 volume, (𝓕 (hf2.toLp f) : Lp ℂ 2 volume)⟫ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [ψ.coeFn_toLp 2 volume] with ξ hξ
      rw [hξ, RCLike.inner_apply', hψ_apply, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal,
        Complex.real_smul]
    have h2 : ⟪ψ.toLp 2 volume, (𝓕 (hf2.toLp f) : Lp ℂ 2 volume)⟫ =
        ⟪(𝓕⁻ ψ).toLp 2 volume, hf2.toLp f⟫ := by
      have h2a : ⟪ψ.toLp 2 volume, (𝓕 (hf2.toLp f) : Lp ℂ 2 volume)⟫ =
          ⟪𝓕 (𝓕⁻ (ψ.toLp 2 volume)), 𝓕 (hf2.toLp f)⟫ := by
        rw [fourier_fourierInv_eq]
      rw [h2a, Lp.inner_fourier_eq, SchwartzMap.toLp_fourierInv_eq]
    have h3 : ⟪(𝓕⁻ ψ).toLp 2 volume, hf2.toLp f⟫ = ∫ x : ℝ, (star ((𝓕⁻ ψ) x)) * f x := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(𝓕⁻ ψ).coeFn_toLp 2 volume, hf2.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply', starRingEnd_apply]
    have hstar : ∀ x : ℝ, star ((𝓕⁻ ψ) x) = 𝓕 φC x := by
      intro x
      have hinv : (𝓕⁻ ψ) x = 𝓕⁻ (ψ : ℝ → ℂ) x := congrFun (SchwartzMap.fourierInv_coe ψ) x
      rw [hinv, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul,
        Real.fourier_real_eq_integral_exp_smul]
      have hint_ψ : Integrable
          (fun v : ℝ => Complex.exp (↑(-2 * π * v * -x) * Complex.I) • ψ v) volume := by
        have hmeas : AEStronglyMeasurable
            (fun v : ℝ => Complex.exp (↑(-2 * π * v * -x) * Complex.I) • ψ v) volume := by
          have hc : Continuous fun v : ℝ => Complex.exp (↑(-2 * π * v * -x) * Complex.I) := by
            fun_prop
          exact hc.aestronglyMeasurable.smul ψ.continuous.aestronglyMeasurable
        refine ψ.integrable.norm.mono' hmeas (Filter.Eventually.of_forall fun v => ?_)
        rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      have hconj := (Complex.conjCLE.toContinuousLinearMap).integral_comp_comm hint_ψ
      have hst : ∀ z : ℂ, star z = (Complex.conjCLE.toContinuousLinearMap) z := fun _ => by simp
      rw [hst, ← hconj]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      dsimp only
      rw [← hst, Complex.star_def, smul_eq_mul, smul_eq_mul, map_mul, ← Complex.exp_conj,
        map_mul, Complex.conj_ofReal, Complex.conj_I, hψ_apply, Complex.conj_ofReal]
      congr 2
      push_cast
      ring
    rw [h1, h2, h3]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hstar x]
  rw [hL, hR]

private lemma plancherel_inner_real {u v : ℝ → ℝ}
    (hu1 : Integrable u volume) (hu2 : MemLp (fun x => Complex.ofReal (u x)) 2 volume)
    (hv1 : Integrable v volume) (hv2 : MemLp (fun x => Complex.ofReal (v x)) 2 volume) :
    let uC : ℝ → ℂ := fun x => Complex.ofReal (u x)
    let vC : ℝ → ℂ := fun x => Complex.ofReal (v x)
    Integrable (fun ξ : ℝ => star (𝓕 uC ξ) * 𝓕 vC ξ) volume ∧
      (∫ ξ : ℝ, (star (𝓕 uC ξ) * 𝓕 vC ξ).re) = ∫ x : ℝ, u x * v x ∧
      Integrable (fun ξ : ℝ => ‖𝓕 uC ξ‖ ^ 2) volume ∧
      (∫ ξ : ℝ, ‖𝓕 uC ξ‖ ^ 2) = ∫ x : ℝ, u x ^ 2 := by
  intro uC vC
  have huC1 : Integrable uC volume := integrable_complex_of_real hu1
  have hvC1 : Integrable vC volume := integrable_complex_of_real hv1
  have hae_u := fourier_L1_ae_eq_L2 huC1 hu2
  have hae_v := fourier_L1_ae_eq_L2 hvC1 hv2
  set Fu : Lp ℂ 2 volume := 𝓕 (hu2.toLp uC)
  set Fv : Lp ℂ 2 volume := 𝓕 (hv2.toLp vC)
  have hint_prod : Integrable (fun ξ : ℝ => star (𝓕 uC ξ) * 𝓕 vC ξ) volume := by
    have hL2 : Integrable (fun ξ : ℝ => inner ℂ (Fu ξ) (Fv ξ)) volume := L2.integrable_inner Fu Fv
    refine hL2.congr ?_
    filter_upwards [hae_u, hae_v] with ξ h1 h2
    rw [h1, h2, RCLike.inner_apply', starRingEnd_apply]
  have hinner_eq : (∫ ξ : ℝ, star (𝓕 uC ξ) * 𝓕 vC ξ) = ∫ x : ℝ, Complex.ofReal (u x * v x) := by
    have h1 : (∫ ξ : ℝ, star (𝓕 uC ξ) * 𝓕 vC ξ) = ⟪Fu, Fv⟫ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hae_u, hae_v] with ξ h1 h2
      rw [h1, h2, RCLike.inner_apply', starRingEnd_apply]
    have h2 : ⟪Fu, Fv⟫ = ⟪hu2.toLp uC, hv2.toLp vC⟫ := Lp.inner_fourier_eq _ _
    have h3 : ⟪hu2.toLp uC, hv2.toLp vC⟫ = ∫ x : ℝ, Complex.ofReal (u x * v x) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hu2.coeFn_toLp, hv2.coeFn_toLp] with x h1 h2
      rw [h1, h2, RCLike.inner_apply', starRingEnd_apply, Complex.star_def]
      simp
    rw [h1, h2, h3]
  have hre_eq : (∫ ξ : ℝ, (star (𝓕 uC ξ) * 𝓕 vC ξ).re) = ∫ x : ℝ, u x * v x := by
    have hcomm := Complex.reCLM.integral_comp_comm hint_prod
    change (∫ ξ : ℝ, Complex.reCLM (star (𝓕 uC ξ) * 𝓕 vC ξ)) = _
    rw [hcomm, hinner_eq]
    have hint_uv : Integrable (fun x : ℝ => u x * v x) volume := by
      have hL2 : Integrable (fun x : ℝ => inner ℂ (hu2.toLp uC x) (hv2.toLp vC x)) volume :=
        L2.integrable_inner _ _
      have hC : Integrable (fun x : ℝ => Complex.ofReal (u x * v x)) volume := by
        refine hL2.congr ?_
        filter_upwards [hu2.coeFn_toLp, hv2.coeFn_toLp] with x h1 h2
        rw [h1, h2, RCLike.inner_apply', starRingEnd_apply, Complex.star_def]
        simp
      exact (Complex.reCLM.integrable_comp hC).congr (Filter.Eventually.of_forall fun x => by simp)
    have hcomm2 := Complex.reCLM.integral_comp_comm (integrable_complex_of_real hint_uv)
    simpa using hcomm2.symm
  have hsq_ae : (fun ξ : ℝ => (star (𝓕 uC ξ) * 𝓕 uC ξ).re) = fun ξ : ℝ => ‖𝓕 uC ξ‖ ^ 2 := by
    ext ξ
    rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hint_sq_C : Integrable (fun ξ : ℝ => star (𝓕 uC ξ) * 𝓕 uC ξ) volume := by
    have hL2 : Integrable (fun ξ : ℝ => inner ℂ (Fu ξ) (Fu ξ)) volume := L2.integrable_inner Fu Fu
    refine hL2.congr ?_
    filter_upwards [hae_u] with ξ h1
    rw [h1, RCLike.inner_apply', starRingEnd_apply]
  have hint_sq : Integrable (fun ξ : ℝ => ‖𝓕 uC ξ‖ ^ 2) volume := by
    rw [← hsq_ae]
    exact Complex.reCLM.integrable_comp hint_sq_C
  have hsq_eq : (∫ ξ : ℝ, ‖𝓕 uC ξ‖ ^ 2) = ∫ x : ℝ, u x ^ 2 := by
    have hself : (∫ ξ : ℝ, star (𝓕 uC ξ) * 𝓕 uC ξ) = ∫ x : ℝ, Complex.ofReal (u x ^ 2) := by
      have h1 : (∫ ξ : ℝ, star (𝓕 uC ξ) * 𝓕 uC ξ) = ⟪Fu, Fu⟫ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hae_u] with ξ h1
        rw [h1, RCLike.inner_apply', starRingEnd_apply]
      have h2 : ⟪Fu, Fu⟫ = ⟪hu2.toLp uC, hu2.toLp uC⟫ := Lp.inner_fourier_eq _ _
      have h3 : ⟪hu2.toLp uC, hu2.toLp uC⟫ = ∫ x : ℝ, Complex.ofReal (u x ^ 2) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hu2.coeFn_toLp] with x h1
        rw [h1, RCLike.inner_apply', starRingEnd_apply, Complex.star_def]
        simp [sq]
      rw [h1, h2, h3]
    have hcomm := Complex.reCLM.integral_comp_comm hint_sq_C
    rw [← hsq_ae]
    change (∫ ξ : ℝ, Complex.reCLM (star (𝓕 uC ξ) * 𝓕 uC ξ)) = _
    rw [hcomm, hself]
    have hint_u2 : Integrable (fun x : ℝ => u x ^ 2) volume := by
      have hL2 : Integrable (fun x : ℝ => inner ℂ (hu2.toLp uC x) (hu2.toLp uC x)) volume :=
        L2.integrable_inner _ _
      have hC : Integrable (fun x : ℝ => Complex.ofReal (u x ^ 2)) volume := by
        refine hL2.congr ?_
        filter_upwards [hu2.coeFn_toLp] with x h1
        rw [h1, RCLike.inner_apply', starRingEnd_apply, Complex.star_def]
        simp [sq]
      exact (Complex.reCLM.integrable_comp hC).congr
        (Filter.Eventually.of_forall fun x => by dsimp only; rw [Complex.reCLM_apply, Complex.ofReal_re])
    have hcomm2 := Complex.reCLM.integral_comp_comm (integrable_complex_of_real hint_u2)
    change Complex.reCLM (∫ x : ℝ, Complex.ofReal (u x ^ 2)) = _
    rw [← hcomm2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => Complex.ofReal_re _)
  exact ⟨hint_prod, hre_eq, hint_sq, hsq_eq⟩

private lemma fourier_comp_add_right_real (f : ℝ → ℂ) (a ξ : ℝ) :
    𝓕 (fun t : ℝ => f (t + a)) ξ = Complex.exp (↑(2 * π * a * ξ) * Complex.I) * 𝓕 f ξ := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← integral_const_mul,
    ← integral_sub_right_eq_self
      (fun t : ℝ => Complex.exp (↑(-2 * π * t * ξ) * Complex.I) • f (t + a)) a]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [sub_add_cancel, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private lemma inner_cosine_eq_fourier {u v : ℝ → ℝ}
    (hu : Integrable u volume) (hv : Integrable v volume) (ξ : ℝ) :
    (∫ s : ℝ, u s * (∫ t : ℝ, v t * cos (2 * π * ξ * (t - s)))) =
      (star (𝓕 (fun s : ℝ => Complex.ofReal (u s)) ξ) *
        𝓕 (fun t : ℝ => Complex.ofReal (v t)) ξ).re := by
  let uC : ℝ → ℂ := fun s => Complex.ofReal (u s)
  let vC : ℝ → ℂ := fun t => Complex.ofReal (v t)
  have huC : Integrable uC volume := integrable_complex_of_real hu
  have hvC : Integrable vC volume := integrable_complex_of_real hv
  have hstar_u : star (𝓕 uC ξ) =
      ∫ s : ℝ, Complex.exp (↑(2 * π * s * ξ) * Complex.I) * Complex.ofReal (u s) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hint1 : Integrable (fun s : ℝ => Complex.exp (↑(-2 * π * s * ξ) * Complex.I) • uC s) volume := by
      have := (Real.fourierIntegral_convergent_iff (V := ℝ) (E := ℂ) ξ).mpr huC
      simpa [Real.fourierChar_apply, Circle.smul_def, mul_neg, neg_mul, mul_assoc, mul_comm] using this
    have hconj := (Complex.conjCLE.toContinuousLinearMap).integral_comp_comm hint1
    have hst : ∀ z : ℂ, star z = (Complex.conjCLE.toContinuousLinearMap) z := fun _ => by simp
    rw [hst, ← hconj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    dsimp only [uC]
    rw [← hst, Complex.star_def, smul_eq_mul, map_mul, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal]
    congr 2
    push_cast
    ring
  have hFv : 𝓕 vC ξ =
      ∫ t : ℝ, Complex.exp (↑(-2 * π * t * ξ) * Complex.I) * Complex.ofReal (v t) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp only [smul_eq_mul, vC]
  have hinner_eq : ∀ s : ℝ,
      (Complex.exp (↑(2 * π * s * ξ) * Complex.I) * Complex.ofReal (u s)) * 𝓕 vC ξ =
      Complex.ofReal (u s) *
        ∫ t : ℝ, Complex.ofReal (v t) * Complex.exp (↑(-2 * π * ξ * (t - s)) * Complex.I) := by
    intro s
    rw [hFv, mul_comm (Complex.exp _) (Complex.ofReal (u s)), mul_assoc]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [← mul_assoc, ← Complex.exp_add, mul_comm _ (Complex.ofReal (v t))]
    congr 2
    push_cast
    ring
  have hprod : star (𝓕 uC ξ) * 𝓕 vC ξ =
      ∫ s : ℝ, Complex.ofReal (u s) *
        ∫ t : ℝ, Complex.ofReal (v t) * Complex.exp (↑(-2 * π * ξ * (t - s)) * Complex.I) := by
    rw [hstar_u, ← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall hinner_eq)
  rw [hprod]
  have hint_outer : Integrable (fun s : ℝ => Complex.ofReal (u s) *
      ∫ t : ℝ, Complex.ofReal (v t) * Complex.exp (↑(-2 * π * ξ * (t - s)) * Complex.I)) volume := by
    simp_rw [← hinner_eq]
    have hbase : Integrable (fun s : ℝ =>
        Complex.exp (↑(2 * π * s * ξ) * Complex.I) * Complex.ofReal (u s)) volume := by
      have hmeas : AEStronglyMeasurable
          (fun s : ℝ => Complex.exp (↑(2 * π * s * ξ) * Complex.I) * Complex.ofReal (u s)) volume := by
        have hc : Continuous fun s : ℝ => Complex.exp (↑(2 * π * s * ξ) * Complex.I) := by fun_prop
        exact hc.aestronglyMeasurable.mul huC.aestronglyMeasurable
      refine hu.norm.mono' hmeas (Filter.Eventually.of_forall fun s => ?_)
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
    exact hbase.mul_const (𝓕 vC ξ)
  change _ = Complex.reCLM (∫ s : ℝ, Complex.ofReal (u s) *
    ∫ t : ℝ, Complex.ofReal (v t) * Complex.exp (↑(-2 * π * ξ * (t - s)) * Complex.I))
  rw [← Complex.reCLM.integral_comp_comm hint_outer]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  dsimp only
  have hint_t : Integrable (fun t : ℝ =>
      Complex.ofReal (v t) * Complex.exp (↑(-2 * π * ξ * (t - s)) * Complex.I)) volume := by
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ => Complex.ofReal (v t) * Complex.exp (↑(-2 * π * ξ * (t - s)) * Complex.I)) volume := by
      refine hvC.aestronglyMeasurable.mul ?_
      have hc : Continuous fun t : ℝ => Complex.exp (↑(-2 * π * ξ * (t - s)) * Complex.I) := by
        fun_prop
      exact hc.aestronglyMeasurable
    refine hv.norm.mono' hmeas (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one]
  change u s * (∫ t : ℝ, v t * cos (2 * π * ξ * (t - s))) =
    (Complex.ofReal (u s) *
      ∫ t : ℝ, Complex.ofReal (v t) * Complex.exp (↑(-2 * π * ξ * (t - s)) * Complex.I)).re
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  change (∫ t : ℝ, v t * cos (2 * π * ξ * (t - s))) =
    Complex.reCLM (∫ t : ℝ, Complex.ofReal (v t) *
      Complex.exp (↑(-2 * π * ξ * (t - s)) * Complex.I))
  rw [← Complex.reCLM.integral_comp_comm hint_t]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  change v t * cos (2 * π * ξ * (t - s)) =
    (Complex.ofReal (v t) * Complex.exp (↑(-2 * π * ξ * (t - s)) * Complex.I)).re
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re]
  congr 1
  have : -2 * π * ξ * (t - s) = -(2 * π * ξ * (t - s)) := by ring
  rw [this, Real.cos_neg]

private lemma plancherel_cosine_shift {u v : ℝ → ℝ}
    (hu1 : Integrable u volume) (hu2 : MemLp (fun x => Complex.ofReal (u x)) 2 volume)
    (hv1 : Integrable v volume) (hv2 : MemLp (fun x => Complex.ofReal (v x)) 2 volume) (a : ℝ) :
    let uC : ℝ → ℂ := fun x => Complex.ofReal (u x)
    let vC : ℝ → ℂ := fun x => Complex.ofReal (v x)
    (∫ ξ : ℝ, (1 - cos (2 * π * a * ξ)) * (star (𝓕 uC ξ) * 𝓕 vC ξ).re) =
      ∫ s : ℝ, u s * (v s - (v (s + a) + v (s - a)) / 2) := by
  intro uC vC
  let vp : ℝ → ℝ := fun t => v (t + a)
  let vm : ℝ → ℝ := fun t => v (t - a)
  have hvp1 : Integrable vp volume := hv1.comp_add_right a
  have hvm1 : Integrable vm volume := by
    simpa [vm, sub_eq_add_neg] using hv1.comp_add_right (-a)
  have hvp2 : MemLp (fun t : ℝ => Complex.ofReal (vp t)) 2 volume :=
    hv2.comp_measurePreserving (measurePreserving_add_right volume a)
  have hvm2 : MemLp (fun t : ℝ => Complex.ofReal (vm t)) 2 volume :=
    (hv2.comp_measurePreserving (measurePreserving_add_right volume (-a))).ae_eq
      (Filter.Eventually.of_forall fun t => by simp [vm, sub_eq_add_neg])
  have hp0 := plancherel_inner_real hu1 hu2 hv1 hv2
  have hpp := plancherel_inner_real hu1 hu2 hvp1 hvp2
  have hpm := plancherel_inner_real hu1 hu2 hvm1 hvm2
  have hint0 : Integrable (fun ξ : ℝ => (star (𝓕 uC ξ) * 𝓕 vC ξ).re) volume :=
    Complex.reCLM.integrable_comp hp0.1
  have hintp : Integrable (fun ξ : ℝ => (star (𝓕 uC ξ) * 𝓕 (fun t => Complex.ofReal (vp t)) ξ).re) volume :=
    Complex.reCLM.integrable_comp hpp.1
  have hintm : Integrable (fun ξ : ℝ => (star (𝓕 uC ξ) * 𝓕 (fun t => Complex.ofReal (vm t)) ξ).re) volume :=
    Complex.reCLM.integrable_comp hpm.1
  have hcos_eq : ∀ ξ : ℝ,
      (1 - cos (2 * π * a * ξ)) * (star (𝓕 uC ξ) * 𝓕 vC ξ).re =
        (star (𝓕 uC ξ) * 𝓕 vC ξ).re -
          ((star (𝓕 uC ξ) * 𝓕 (fun t => Complex.ofReal (vp t)) ξ).re +
            (star (𝓕 uC ξ) * 𝓕 (fun t => Complex.ofReal (vm t)) ξ).re) / 2 := by
    intro ξ
    have h1 : 𝓕 (fun t : ℝ => Complex.ofReal (vp t)) ξ =
        Complex.exp (↑(2 * π * a * ξ) * Complex.I) * 𝓕 vC ξ :=
      fourier_comp_add_right_real vC a ξ
    have h2 : 𝓕 (fun t : ℝ => Complex.ofReal (vm t)) ξ =
        Complex.exp (↑(-2 * π * a * ξ) * Complex.I) * 𝓕 vC ξ := by
      have := fourier_comp_add_right_real vC (-a) ξ
      simpa [vm, sub_eq_add_neg, mul_neg, neg_mul] using this
    have hsum : ∀ z : ℂ, (Complex.exp (↑(2 * π * a * ξ) * Complex.I) * z).re +
        (Complex.exp (↑(-2 * π * a * ξ) * Complex.I) * z).re =
        2 * cos (2 * π * a * ξ) * z.re := by
      intro z
      rw [Complex.mul_re, Complex.mul_re,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      have hneg : -2 * π * a * ξ = -(2 * π * a * ξ) := by ring
      rw [hneg, Real.cos_neg, Real.sin_neg]
      ring
    rw [h1, h2]
    have hz1 : star (𝓕 uC ξ) * (Complex.exp (↑(2 * π * a * ξ) * Complex.I) * 𝓕 vC ξ) =
        Complex.exp (↑(2 * π * a * ξ) * Complex.I) * (star (𝓕 uC ξ) * 𝓕 vC ξ) := by ring
    have hz2 : star (𝓕 uC ξ) * (Complex.exp (↑(-2 * π * a * ξ) * Complex.I) * 𝓕 vC ξ) =
        Complex.exp (↑(-2 * π * a * ξ) * Complex.I) * (star (𝓕 uC ξ) * 𝓕 vC ξ) := by ring
    rw [hz1, hz2, hsum (star (𝓕 uC ξ) * 𝓕 vC ξ)]
    ring
  simp_rw [hcos_eq]
  have hint_pm : Integrable (fun ξ : ℝ =>
      ((star (𝓕 uC ξ) * 𝓕 (fun t => Complex.ofReal (vp t)) ξ).re +
        (star (𝓕 uC ξ) * 𝓕 (fun t => Complex.ofReal (vm t)) ξ).re) / 2) volume :=
    (hintp.add hintm).div_const 2
  rw [integral_sub hint0 hint_pm, integral_div, integral_add hintp hintm,
    hp0.2.1, hpp.2.1, hpm.2.1]
  have huv0 : Integrable (fun s : ℝ => u s * v s) volume := by
    have hL2 : Integrable (fun s : ℝ => inner ℂ (hu2.toLp uC s) (hv2.toLp vC s)) volume :=
      L2.integrable_inner _ _
    have hC : Integrable (fun s : ℝ => Complex.ofReal (u s * v s)) volume := by
      refine hL2.congr ?_
      filter_upwards [hu2.coeFn_toLp, hv2.coeFn_toLp] with s h1 h2
      rw [h1, h2, RCLike.inner_apply', starRingEnd_apply, Complex.star_def]; simp
    exact (Complex.reCLM.integrable_comp hC).congr (Filter.Eventually.of_forall fun s => by simp)
  have huvp : Integrable (fun s : ℝ => u s * vp s) volume := by
    have hL2 : Integrable (fun s : ℝ =>
        inner ℂ (hu2.toLp uC s) (hvp2.toLp (fun t => Complex.ofReal (vp t)) s)) volume :=
      L2.integrable_inner _ _
    have hC : Integrable (fun s : ℝ => Complex.ofReal (u s * vp s)) volume := by
      refine hL2.congr ?_
      filter_upwards [hu2.coeFn_toLp, hvp2.coeFn_toLp] with s h1 h2
      rw [h1, h2, RCLike.inner_apply', starRingEnd_apply, Complex.star_def]; simp
    exact (Complex.reCLM.integrable_comp hC).congr (Filter.Eventually.of_forall fun s => by simp)
  have huvm : Integrable (fun s : ℝ => u s * vm s) volume := by
    have hL2 : Integrable (fun s : ℝ =>
        inner ℂ (hu2.toLp uC s) (hvm2.toLp (fun t => Complex.ofReal (vm t)) s)) volume :=
      L2.integrable_inner _ _
    have hC : Integrable (fun s : ℝ => Complex.ofReal (u s * vm s)) volume := by
      refine hL2.congr ?_
      filter_upwards [hu2.coeFn_toLp, hvm2.coeFn_toLp] with s h1 h2
      rw [h1, h2, RCLike.inner_apply', starRingEnd_apply, Complex.star_def]; simp
    exact (Complex.reCLM.integrable_comp hC).congr (Filter.Eventually.of_forall fun s => by simp)
  have huv_pm : Integrable (fun s : ℝ => (u s * vp s + u s * vm s) / 2) volume :=
    (huvp.add huvm).div_const 2
  rw [← integral_add huvp huvm, ← integral_div, ← integral_sub huv0 huv_pm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  dsimp only [vp, vm]
  ring

private noncomputable def rotP (θ s u : ℝ) : ℝ × ℝ :=
  (s * cos θ - u * sin θ, s * sin θ + u * cos θ)

private noncomputable def indF (K : Set (ℝ × ℝ)) (θ s u : ℝ) : ℝ :=
  K.indicator (fun _ => (1 : ℝ)) (rotP θ s u)

private noncomputable def secW (K : Set (ℝ × ℝ)) (θ s : ℝ) : ℝ :=
  ∫ u : ℝ, indF K θ s u

private noncomputable def chordG (K : Set (ℝ × ℝ)) (θ s d : ℝ) : ℝ :=
  ∫ u : ℝ, indF K θ s u * indF K θ s (u + d)

private noncomputable def corI (K : Set (ℝ × ℝ)) (θ ξ d : ℝ) : ℝ :=
  ∫ s : ℝ, chordG K θ s d / secW K θ s *
    (∫ t : ℝ, secW K θ t * cos (2 * π * ξ * (t - s)))

private lemma norm_bound_of_compact {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ θ s u : ℝ, rotP θ s u ∈ K → s ∈ Icc (-M) M ∧ u ∈ Icc (-M) M := by
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : ℝ × ℝ)
  refine ⟨2 * max 0 R, by positivity, fun θ s u hmem => ?_⟩
  have hM0 : 0 ≤ 2 * max 0 R := by positivity
  have hball : dist (rotP θ s u) (0 : ℝ × ℝ) ≤ R := hKR hmem
  rw [dist_zero_right, Prod.norm_def] at hball
  have h1 : |(rotP θ s u).1| ≤ max 0 R := (le_max_left _ _).trans (hball.trans (le_max_right 0 R))
  have h2 : |(rotP θ s u).2| ≤ max 0 R := (le_max_right _ _).trans (hball.trans (le_max_right 0 R))
  have hsq : s ^ 2 + u ^ 2 = (rotP θ s u).1 ^ 2 + (rotP θ s u).2 ^ 2 := by
    calc s ^ 2 + u ^ 2 = (s ^ 2 + u ^ 2) * (cos θ ^ 2 + sin θ ^ 2) := by
            rw [cos_sq_add_sin_sq, mul_one]
      _ = (rotP θ s u).1 ^ 2 + (rotP θ s u).2 ^ 2 := by dsimp [rotP]; ring
  have hle1 : (rotP θ s u).1 ^ 2 ≤ (max 0 R) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hle2 : (rotP θ s u).2 ^ 2 ≤ (max 0 R) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have hsum : s ^ 2 + u ^ 2 ≤ (2 * max 0 R) ^ 2 := by
    rw [hsq]; nlinarith [sq_nonneg (max 0 R)]
  have hs_abs : |s| ≤ 2 * max 0 R := (sq_le_sq₀ (abs_nonneg s) hM0).mp (by
    rw [sq_abs]; linarith [sq_nonneg u])
  have hu_abs : |u| ≤ 2 * max 0 R := (sq_le_sq₀ (abs_nonneg u) hM0).mp (by
    rw [sq_abs]; linarith [sq_nonneg s])
  exact ⟨abs_le.mp hs_abs, abs_le.mp hu_abs⟩

private lemma indF_bounds (K : Set (ℝ × ℝ)) (θ s u : ℝ) :
    0 ≤ indF K θ s u ∧ indF K θ s u ≤ 1 := by
  by_cases h : rotP θ s u ∈ K <;> simp [indF, h]

private lemma indF_zero_u {K : Set (ℝ × ℝ)} {M : ℝ}
    (hnb : ∀ θ s u : ℝ, rotP θ s u ∈ K → s ∈ Icc (-M) M ∧ u ∈ Icc (-M) M)
    (θ s u : ℝ) (hu : u ∉ Icc (-M) M) : indF K θ s u = 0 := by
  have hnot : rotP θ s u ∉ K := fun h => hu (hnb θ s u h).2
  simp [indF, hnot]

private lemma indF_zero_s {K : Set (ℝ × ℝ)} {M : ℝ}
    (hnb : ∀ θ s u : ℝ, rotP θ s u ∈ K → s ∈ Icc (-M) M ∧ u ∈ Icc (-M) M)
    (θ s u : ℝ) (hs : s ∉ Icc (-M) M) : indF K θ s u = 0 := by
  have hnot : rotP θ s u ∉ K := fun h => hs (hnb θ s u h).1
  simp [indF, hnot]

private lemma indF_prod_zero_d {K : Set (ℝ × ℝ)} {M : ℝ}
    (hnb : ∀ θ s u : ℝ, rotP θ s u ∈ K → s ∈ Icc (-M) M ∧ u ∈ Icc (-M) M)
    (θ s d u : ℝ) (hd : d ∉ Icc (-(2 * M)) (2 * M)) :
    indF K θ s u * indF K θ s (u + d) = 0 := by
  by_cases h1 : rotP θ s u ∈ K
  · by_cases h2 : rotP θ s (u + d) ∈ K
    · exfalso
      have hu1 := (hnb θ s u h1).2
      have hu2 := (hnb θ s (u + d) h2).2
      exact hd ⟨by linarith [hu1.2, hu2.1], by linarith [hu1.1, hu2.2]⟩
    · simp [indF, h2]
  · simp [indF, h1]

private lemma secW_meas_all {K : Set (ℝ × ℝ)} (hKm : MeasurableSet K) :
    Measurable fun q : ℝ × ℝ => secW K q.1 q.2 := by
  have hp : Measurable fun q : (ℝ × ℝ) × ℝ => rotP q.1.1 q.1.2 q.2 := by
    unfold rotP
    exact (((measurable_snd.comp measurable_fst).mul
        (continuous_cos.measurable.comp (measurable_fst.comp measurable_fst))).sub
      (measurable_snd.mul (continuous_sin.measurable.comp (measurable_fst.comp measurable_fst)))).prodMk
      (((measurable_snd.comp measurable_fst).mul
        (continuous_sin.measurable.comp (measurable_fst.comp measurable_fst))).add
      (measurable_snd.mul (continuous_cos.measurable.comp (measurable_fst.comp measurable_fst))))
  exact ((measurable_const.indicator hKm).comp hp).stronglyMeasurable.integral_prod_right'.measurable

private lemma chordG_meas_all {K : Set (ℝ × ℝ)} (hKm : MeasurableSet K) :
    Measurable fun q : (ℝ × ℝ) × ℝ => chordG K q.1.1 q.1.2 q.2 := by
  have hmθ : Measurable fun q : ((ℝ × ℝ) × ℝ) × ℝ => q.1.1.1 :=
    measurable_fst.comp (measurable_fst.comp measurable_fst)
  have hms : Measurable fun q : ((ℝ × ℝ) × ℝ) × ℝ => q.1.1.2 :=
    measurable_snd.comp (measurable_fst.comp measurable_fst)
  have hmd : Measurable fun q : ((ℝ × ℝ) × ℝ) × ℝ => q.1.2 :=
    measurable_snd.comp measurable_fst
  have hmu : Measurable fun q : ((ℝ × ℝ) × ℝ) × ℝ => q.2 := measurable_snd
  have hp1 : Measurable fun q : ((ℝ × ℝ) × ℝ) × ℝ => rotP q.1.1.1 q.1.1.2 q.2 := by
    unfold rotP
    exact ((hms.mul (continuous_cos.measurable.comp hmθ)).sub
      (hmu.mul (continuous_sin.measurable.comp hmθ))).prodMk
      ((hms.mul (continuous_sin.measurable.comp hmθ)).add
      (hmu.mul (continuous_cos.measurable.comp hmθ)))
  have hp2 : Measurable fun q : ((ℝ × ℝ) × ℝ) × ℝ => rotP q.1.1.1 q.1.1.2 (q.2 + q.1.2) := by
    unfold rotP
    have hmud := hmu.add hmd
    exact ((hms.mul (continuous_cos.measurable.comp hmθ)).sub
      (hmud.mul (continuous_sin.measurable.comp hmθ))).prodMk
      ((hms.mul (continuous_sin.measurable.comp hmθ)).add
      (hmud.mul (continuous_cos.measurable.comp hmθ)))
  exact (((measurable_const.indicator hKm).comp hp1).mul
    ((measurable_const.indicator hKm).comp hp2)).stronglyMeasurable.integral_prod_right'.measurable

private lemma corI_meas_all {K : Set (ℝ × ℝ)} (hKm : MeasurableSet K) :
    Measurable fun q : ℝ × (ℝ × ℝ) => corI K q.1 q.2.1 q.2.2 := by
  have hw_m := secW_meas_all hKm
  have hg_m := chordG_meas_all hKm
  have hinner : Measurable fun r : (ℝ × (ℝ × ℝ)) × ℝ =>
      ∫ t : ℝ, secW K r.1.1 t * cos (2 * π * r.1.2.1 * (t - r.2)) := by
    have h1 : Measurable fun z : ((ℝ × (ℝ × ℝ)) × ℝ) × ℝ => secW K z.1.1.1 z.2 :=
      hw_m.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
    have h2 : Measurable fun z : ((ℝ × (ℝ × ℝ)) × ℝ) × ℝ =>
        cos (2 * π * z.1.1.2.1 * (z.2 - z.1.2)) :=
      continuous_cos.measurable.comp
        ((measurable_const.mul (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst)))).mul
          (measurable_snd.sub (measurable_snd.comp measurable_fst)))
    exact (h1.mul h2).stronglyMeasurable.integral_prod_right'.measurable
  have hm_g : Measurable fun r : (ℝ × (ℝ × ℝ)) × ℝ => chordG K r.1.1 r.2 r.1.2.2 :=
    hg_m.comp (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_fst)))
  have hm_w : Measurable fun r : (ℝ × (ℝ × ℝ)) × ℝ => secW K r.1.1 r.2 :=
    hw_m.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact ((hm_g.div hm_w).mul hinner).stronglyMeasurable.integral_prod_right'.measurable

private lemma measurable_pair_const_left (a : ℝ) : Measurable (fun x : ℝ => (a, x)) :=
  measurable_const.prodMk measurable_id

private lemma measurable_pair_const_right (b : ℝ) : Measurable (fun x : ℝ => (x, b)) :=
  measurable_id.prodMk measurable_const

private lemma measurable_triple_mid (θ d : ℝ) : Measurable (fun s : ℝ => ((θ, s), d)) :=
  (measurable_const.prodMk measurable_id).prodMk measurable_const

private lemma measurable_slice_r (θ : ℝ) : Measurable (fun r : ℝ × ℝ => (θ, r)) :=
  measurable_const.prodMk measurable_id

private lemma measurable_slice_xi (θ d : ℝ) : Measurable (fun ξ : ℝ => (θ, (ξ, d))) :=
  measurable_const.prodMk (measurable_id.prodMk measurable_const)

private lemma integral_indicator_Icc_const {M c : ℝ} (hM : 0 ≤ M) :
    (∫ x : ℝ, (Icc (-M) M).indicator (fun _ => c) x) = 2 * M * c := by
  rw [integral_indicator_const c measurableSet_Icc, smul_eq_mul, Measure.real,
    Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ M - -M)]
  ring

private lemma secW_chordG_props {K : Set (ℝ × ℝ)} (hKm : MeasurableSet K) {M : ℝ} (hM0 : 0 ≤ M)
    (hnb : ∀ θ s u : ℝ, rotP θ s u ∈ K → s ∈ Icc (-M) M ∧ u ∈ Icc (-M) M) :
    (∀ θ s, 0 ≤ secW K θ s ∧ secW K θ s ≤ 2 * M) ∧
    (∀ θ s, s ∉ Icc (-M) M → secW K θ s = 0) ∧
    (∀ θ s d, 0 ≤ chordG K θ s d ∧ chordG K θ s d ≤ secW K θ s) ∧
    (∀ θ s d, s ∉ Icc (-M) M → chordG K θ s d = 0) ∧
    (∀ θ s d, d ∉ Icc (-(2 * M)) (2 * M) → chordG K θ s d = 0) := by
  have hf_meas : ∀ θ s : ℝ, Measurable (indF K θ s) := fun θ s =>
    (measurable_const.indicator hKm).comp
      (((measurable_const.mul measurable_const).sub (measurable_id.mul measurable_const)).prodMk
        ((measurable_const.mul measurable_const).add (measurable_id.mul measurable_const)))
  have hf_int : ∀ θ s : ℝ, Integrable (indF K θ s) volume := fun θ s =>
    integrable_of_bounded_Icc hM0 zero_le_one (hf_meas θ s)
      (fun u => by rw [abs_of_nonneg (indF_bounds K θ s u).1]; exact (indF_bounds K θ s u).2)
      (indF_zero_u hnb θ s)
  have hfp_int : ∀ θ s d : ℝ, Integrable (fun u => indF K θ s u * indF K θ s (u + d)) volume := by
    intro θ s d
    have hm : Measurable fun u => indF K θ s u * indF K θ s (u + d) :=
      (hf_meas θ s).mul ((hf_meas θ s).comp (measurable_id.add measurable_const))
    refine integrable_of_bounded_Icc hM0 zero_le_one hm (fun u => ?_) (fun u hu => ?_)
    · rw [abs_of_nonneg (mul_nonneg (indF_bounds K θ s u).1 (indF_bounds K θ s (u + d)).1)]
      exact (mul_le_mul (indF_bounds K θ s u).2 (indF_bounds K θ s (u + d)).2
        (indF_bounds K θ s (u + d)).1 zero_le_one).trans_eq (mul_one 1)
    · rw [indF_zero_u hnb θ s u hu, zero_mul]
  have hw_b : ∀ θ s, 0 ≤ secW K θ s ∧ secW K θ s ≤ 2 * M := by
    intro θ s
    refine ⟨integral_nonneg fun u => (indF_bounds K θ s u).1, ?_⟩
    have hdom : Integrable ((Icc (-M) M).indicator (fun _ => (1 : ℝ))) volume :=
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator
        measurableSet_Icc
    calc secW K θ s ≤ ∫ u : ℝ, (Icc (-M) M).indicator (fun _ => (1 : ℝ)) u := by
          refine integral_mono (hf_int θ s) hdom fun u => ?_
          by_cases hu : u ∈ Icc (-M) M
          · simp [indicator_of_mem hu, (indF_bounds K θ s u).2]
          · simp [indicator_of_notMem hu, indF_zero_u hnb θ s u hu]
      _ = 2 * M := by rw [integral_indicator_Icc_const hM0, mul_one]
  have hw_zs : ∀ θ s, s ∉ Icc (-M) M → secW K θ s = 0 := fun θ s hs => by
    unfold secW; simp_rw [indF_zero_s hnb θ s _ hs]; exact integral_zero _ _
  have hg_b : ∀ θ s d, 0 ≤ chordG K θ s d ∧ chordG K θ s d ≤ secW K θ s := by
    intro θ s d
    refine ⟨integral_nonneg fun u => mul_nonneg (indF_bounds K θ s u).1 (indF_bounds K θ s (u + d)).1, ?_⟩
    refine integral_mono (hfp_int θ s d) (hf_int θ s) fun u => ?_
    calc indF K θ s u * indF K θ s (u + d) ≤ indF K θ s u * 1 :=
          mul_le_mul_of_nonneg_left (indF_bounds K θ s (u + d)).2 (indF_bounds K θ s u).1
      _ = indF K θ s u := mul_one _
  have hg_zs : ∀ θ s d, s ∉ Icc (-M) M → chordG K θ s d = 0 := fun θ s d hs => by
    have := hg_b θ s d; linarith [hw_zs θ s hs]
  have hg_zd : ∀ θ s d, d ∉ Icc (-(2 * M)) (2 * M) → chordG K θ s d = 0 := fun θ s d hd => by
    unfold chordG; simp_rw [indF_prod_zero_d hnb θ s d _ hd]; exact integral_zero _ _
  exact ⟨hw_b, hw_zs, hg_b, hg_zs, hg_zd⟩

private lemma mul_le_avg_sq (a b : ℝ) : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma corI_L1_and_plancherel {K : Set (ℝ × ℝ)} (hKm : MeasurableSet K) {M : ℝ} (hM0 : 0 ≤ M)
    (hnb : ∀ θ s u : ℝ, rotP θ s u ∈ K → s ∈ Icc (-M) M ∧ u ∈ Icc (-M) M) (θ d : ℝ) :
    Integrable (fun ξ : ℝ => |corI K θ ξ d|) volume ∧
      (∫ ξ : ℝ, |corI K θ ξ d|) ≤ M * (1 + 4 * M ^ 2) ∧
      (∀ a : ℝ, (∫ ξ : ℝ, (1 - cos (2 * π * a * ξ)) * corI K θ ξ d) =
        ∫ s : ℝ, chordG K θ s d / secW K θ s *
          (secW K θ s - (secW K θ (s + a) + secW K θ (s - a)) / 2)) := by
  obtain ⟨hw_b, hw_zs, hg_b, hg_zs, _⟩ := secW_chordG_props hKm hM0 hnb
  have hw_m : Measurable (secW K θ) :=
    (secW_meas_all hKm).comp (measurable_pair_const_left θ)
  have hdiv_m : Measurable (fun s : ℝ => chordG K θ s d / secW K θ s) :=
    ((chordG_meas_all hKm).comp (measurable_triple_mid θ d)).div hw_m
  have hdiv_b : ∀ s, 0 ≤ chordG K θ s d / secW K θ s ∧ chordG K θ s d / secW K θ s ≤ 1 := by
    intro s
    refine ⟨div_nonneg (hg_b θ s d).1 (hw_b θ s).1, ?_⟩
    by_cases hw0 : secW K θ s = 0
    · simp [hw0]
    · exact (div_le_one (lt_of_le_of_ne (hw_b θ s).1 (Ne.symm hw0))).mpr (hg_b θ s d).2
  have hdiv_zs : ∀ s, s ∉ Icc (-M) M → chordG K θ s d / secW K θ s = 0 := fun s hs => by
    simp [hg_zs θ s d hs]
  have hw_int : Integrable (secW K θ) volume :=
    integrable_of_bounded_Icc hM0 (by positivity : (0 : ℝ) ≤ 2 * M) hw_m
      (fun s => by rw [abs_of_nonneg (hw_b θ s).1]; exact (hw_b θ s).2) (hw_zs θ)
  have hw_L2 : MemLp (fun s : ℝ => Complex.ofReal (secW K θ s)) 2 volume :=
    memLp_two_of_bounded_Icc hM0 (by positivity : (0 : ℝ) ≤ 2 * M) hw_m
      (fun s => by rw [abs_of_nonneg (hw_b θ s).1]; exact (hw_b θ s).2) (hw_zs θ)
  have hdiv_int : Integrable (fun s : ℝ => chordG K θ s d / secW K θ s) volume :=
    integrable_of_bounded_Icc hM0 zero_le_one hdiv_m
      (fun s => by rw [abs_of_nonneg (hdiv_b s).1]; exact (hdiv_b s).2) hdiv_zs
  have hdiv_L2 : MemLp (fun s : ℝ => Complex.ofReal (chordG K θ s d / secW K θ s)) 2 volume :=
    memLp_two_of_bounded_Icc hM0 zero_le_one hdiv_m
      (fun s => by rw [abs_of_nonneg (hdiv_b s).1]; exact (hdiv_b s).2) hdiv_zs
  have hI_eq : ∀ ξ : ℝ, corI K θ ξ d =
      (star (𝓕 (fun s : ℝ => Complex.ofReal (chordG K θ s d / secW K θ s)) ξ) *
        𝓕 (fun t : ℝ => Complex.ofReal (secW K θ t)) ξ).re :=
    fun ξ => inner_cosine_eq_fourier hdiv_int hw_int ξ
  have hp1 := plancherel_inner_real hdiv_int hdiv_L2 hw_int hw_L2
  have hp2 := plancherel_inner_real hw_int hw_L2 hdiv_int hdiv_L2
  have hdom_int : Integrable (fun ξ : ℝ =>
      (‖𝓕 (fun s : ℝ => Complex.ofReal (chordG K θ s d / secW K θ s)) ξ‖ ^ 2 +
        ‖𝓕 (fun t : ℝ => Complex.ofReal (secW K θ t)) ξ‖ ^ 2) / 2) volume :=
    (hp1.2.2.1.add hp2.2.2.1).div_const 2
  have hpw : ∀ ξ : ℝ, |corI K θ ξ d| ≤
      (‖𝓕 (fun s : ℝ => Complex.ofReal (chordG K θ s d / secW K θ s)) ξ‖ ^ 2 +
        ‖𝓕 (fun t : ℝ => Complex.ofReal (secW K θ t)) ξ‖ ^ 2) / 2 := by
    intro ξ
    rw [hI_eq ξ]
    have h1 := Complex.abs_re_le_norm
      (star (𝓕 (fun s : ℝ => Complex.ofReal (chordG K θ s d / secW K θ s)) ξ) *
        𝓕 (fun t : ℝ => Complex.ofReal (secW K θ t)) ξ)
    rw [norm_mul, norm_star] at h1
    exact h1.trans (mul_le_avg_sq _ _)
  have hint_I : Integrable (fun ξ : ℝ => |corI K θ ξ d|) volume := by
    have hI_cont : Continuous fun ξ : ℝ => corI K θ ξ d := by
      have h1 : Continuous (𝓕 (fun s : ℝ => Complex.ofReal (chordG K θ s d / secW K θ s))) :=
        VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
          (integrable_complex_of_real hdiv_int)
      have h2 : Continuous (𝓕 (fun t : ℝ => Complex.ofReal (secW K θ t))) :=
        VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
          (integrable_complex_of_real hw_int)
      have h3 : Continuous fun ξ : ℝ =>
          (star (𝓕 (fun s : ℝ => Complex.ofReal (chordG K θ s d / secW K θ s)) ξ) *
            𝓕 (fun t : ℝ => Complex.ofReal (secW K θ t)) ξ).re :=
        Complex.continuous_re.comp ((continuous_star.comp h1).mul h2)
      exact h3.congr fun ξ => (hI_eq ξ).symm
    refine hdom_int.mono' (continuous_abs.comp hI_cont).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    exact hpw ξ
  have hle : (∫ ξ : ℝ, |corI K θ ξ d|) ≤ M * (1 + 4 * M ^ 2) := by
    have h1 : (∫ ξ : ℝ, |corI K θ ξ d|) ≤
        ((∫ s : ℝ, (chordG K θ s d / secW K θ s) ^ 2) + (∫ t : ℝ, secW K θ t ^ 2)) / 2 := by
      calc (∫ ξ : ℝ, |corI K θ ξ d|)
          ≤ ∫ ξ : ℝ, (‖𝓕 (fun s : ℝ => Complex.ofReal (chordG K θ s d / secW K θ s)) ξ‖ ^ 2 +
              ‖𝓕 (fun t : ℝ => Complex.ofReal (secW K θ t)) ξ‖ ^ 2) / 2 :=
            integral_mono hint_I hdom_int hpw
        _ = ((∫ ξ : ℝ, ‖𝓕 (fun s : ℝ => Complex.ofReal (chordG K θ s d / secW K θ s)) ξ‖ ^ 2) +
              (∫ ξ : ℝ, ‖𝓕 (fun t : ℝ => Complex.ofReal (secW K θ t)) ξ‖ ^ 2)) / 2 := by
            rw [integral_div, integral_add hp1.2.2.1 hp2.2.2.1]
        _ = ((∫ s : ℝ, (chordG K θ s d / secW K θ s) ^ 2) + (∫ t : ℝ, secW K θ t ^ 2)) / 2 := by
            rw [hp1.2.2.2, hp2.2.2.2]
    have hdom1 : Integrable ((Icc (-M) M).indicator (fun _ => (1 : ℝ))) volume :=
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator
        measurableSet_Icc
    have hdom2 : Integrable ((Icc (-M) M).indicator (fun _ => (2 * M) ^ 2)) volume :=
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator
        measurableSet_Icc
    have hint_hsq : Integrable (fun s : ℝ => (chordG K θ s d / secW K θ s) ^ 2) volume :=
      integrable_of_bounded_Icc hM0 zero_le_one (hdiv_m.pow_const 2)
        (fun s => by
          rw [abs_of_nonneg (sq_nonneg _), sq]
          exact (mul_le_mul (hdiv_b s).2 (hdiv_b s).2 (hdiv_b s).1 zero_le_one).trans_eq (mul_one 1))
        (fun s hs => by simp [hdiv_zs s hs])
    have hint_wsq : Integrable (fun t : ℝ => secW K θ t ^ 2) volume :=
      integrable_of_bounded_Icc hM0 (by positivity : (0 : ℝ) ≤ (2 * M) ^ 2) (hw_m.pow_const 2)
        (fun t => by
          rw [abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (hw_b θ t).1 (hw_b θ t).2 2)
        (fun t ht => by simp [hw_zs θ t ht])
    have hb1 : (∫ s : ℝ, (chordG K θ s d / secW K θ s) ^ 2) ≤ 2 * M := by
      calc (∫ s : ℝ, (chordG K θ s d / secW K θ s) ^ 2)
          ≤ ∫ s : ℝ, (Icc (-M) M).indicator (fun _ => (1 : ℝ)) s := by
            refine integral_mono hint_hsq hdom1 fun s => ?_
            by_cases hs : s ∈ Icc (-M) M
            · simp only [indicator_of_mem hs, sq]
              exact (mul_le_mul (hdiv_b s).2 (hdiv_b s).2 (hdiv_b s).1 zero_le_one).trans_eq (mul_one 1)
            · simp [indicator_of_notMem hs, hdiv_zs s hs]
        _ = 2 * M := by rw [integral_indicator_Icc_const hM0, mul_one]
    have hb2 : (∫ t : ℝ, secW K θ t ^ 2) ≤ 2 * M * (2 * M) ^ 2 := by
      calc (∫ t : ℝ, secW K θ t ^ 2)
          ≤ ∫ t : ℝ, (Icc (-M) M).indicator (fun _ => (2 * M) ^ 2) t := by
            refine integral_mono hint_wsq hdom2 fun t => ?_
            by_cases ht : t ∈ Icc (-M) M
            · simp only [indicator_of_mem ht]
              exact pow_le_pow_left₀ (hw_b θ t).1 (hw_b θ t).2 2
            · simp [indicator_of_notMem ht, hw_zs θ t ht]
        _ = 2 * M * (2 * M) ^ 2 := integral_indicator_Icc_const hM0
    calc (∫ ξ : ℝ, |corI K θ ξ d|)
        ≤ ((∫ s : ℝ, (chordG K θ s d / secW K θ s) ^ 2) + (∫ t : ℝ, secW K θ t ^ 2)) / 2 := h1
      _ ≤ (2 * M + 2 * M * (2 * M) ^ 2) / 2 := by linarith [hb1, hb2]
      _ = M * (1 + 4 * M ^ 2) := by ring
  have hshift : ∀ a : ℝ, (∫ ξ : ℝ, (1 - cos (2 * π * a * ξ)) * corI K θ ξ d) =
      ∫ s : ℝ, chordG K θ s d / secW K θ s *
        (secW K θ s - (secW K θ (s + a) + secW K θ (s - a)) / 2) := fun a => by
    simp_rw [hI_eq]
    exact plancherel_cosine_shift hdiv_int hdiv_L2 hw_int hw_L2 a
  exact ⟨hint_I, hle, hshift⟩

private lemma corI_slice_meas {K : Set (ℝ × ℝ)} (hKm : MeasurableSet K) (θ : ℝ) :
    Measurable fun r : ℝ × ℝ => corI K θ r.1 r.2 := by
  have hw_m := secW_meas_all hKm
  have hg_m := chordG_meas_all hKm
  have hinner : Measurable fun r : (ℝ × ℝ) × ℝ =>
      ∫ t : ℝ, secW K θ t * cos (2 * π * r.1.1 * (t - r.2)) := by
    have h1 : Measurable fun z : ((ℝ × ℝ) × ℝ) × ℝ => secW K θ z.2 :=
      hw_m.comp (measurable_const (a := θ) |>.prodMk measurable_snd)
    have h2 : Measurable fun z : ((ℝ × ℝ) × ℝ) × ℝ =>
        cos (2 * π * z.1.1.1 * (z.2 - z.1.2)) :=
      continuous_cos.measurable.comp
        ((measurable_const.mul (measurable_fst.comp (measurable_fst.comp measurable_fst))).mul
          (measurable_snd.sub (measurable_snd.comp measurable_fst)))
    exact (h1.mul h2).stronglyMeasurable.integral_prod_right'.measurable
  have hm_g : Measurable fun r : (ℝ × ℝ) × ℝ => chordG K θ r.2 r.1.2 :=
    hg_m.comp ((measurable_const (a := θ) |>.prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst))
  have hm_w : Measurable fun r : (ℝ × ℝ) × ℝ => secW K θ r.2 :=
    hw_m.comp (measurable_const (a := θ) |>.prodMk measurable_snd)
  exact ((hm_g.div hm_w).mul hinner).stronglyMeasurable.integral_prod_right'.measurable

private lemma dominator_slice_integrable {K : Set (ℝ × ℝ)} (hKm : MeasurableSet K) {M : ℝ} (hM0 : 0 ≤ M)
    (hnb : ∀ θ s u : ℝ, rotP θ s u ∈ K → s ∈ Icc (-M) M ∧ u ∈ Icc (-M) M) (θ : ℝ) :
    Integrable (fun r : ℝ × ℝ => 2 * |r.2| * |corI K θ r.1 r.2|) (volume.prod volume) ∧
      (∫⁻ r : ℝ × ℝ, ENNReal.ofReal (2 * |r.2| * |corI K θ r.1 r.2|) ∂(volume.prod volume)) ≤
        ENNReal.ofReal (4 * M * (M * (1 + 4 * M ^ 2))) * volume (Icc (-(2 * M)) (2 * M)) := by
  obtain ⟨_, _, _, _, hg_zd⟩ := secW_chordG_props hKm hM0 hnb
  have hI_zd : ∀ ξ d : ℝ, d ∉ Icc (-(2 * M)) (2 * M) → corI K θ ξ d = 0 := fun ξ d hd => by
    unfold corI; simp_rw [hg_zd θ _ d hd, zero_div, zero_mul]; exact integral_zero _ _
  have hI_r : Measurable fun r : ℝ × ℝ => corI K θ r.1 r.2 := corI_slice_meas hKm θ
  have hm_B : Measurable fun r : ℝ × ℝ => 2 * |r.2| * |corI K θ r.1 r.2| :=
    (measurable_const.mul (continuous_abs.measurable.comp measurable_snd)).mul
      (continuous_abs.measurable.comp hI_r)
  have hm_en : Measurable fun r : ℝ × ℝ => ENNReal.ofReal (2 * |r.2| * |corI K θ r.1 r.2|) :=
    ENNReal.measurable_ofReal.comp hm_B
  have hle : (∫⁻ r : ℝ × ℝ, ENNReal.ofReal (2 * |r.2| * |corI K θ r.1 r.2|) ∂(volume.prod volume)) ≤
      ENNReal.ofReal (4 * M * (M * (1 + 4 * M ^ 2))) * volume (Icc (-(2 * M)) (2 * M)) := by
    rw [lintegral_prod _ hm_en.aemeasurable, lintegral_lintegral_swap hm_en.aemeasurable]
    calc (∫⁻ d : ℝ, ∫⁻ ξ : ℝ, ENNReal.ofReal (2 * |d| * |corI K θ ξ d|))
        ≤ ∫⁻ d : ℝ, (Icc (-(2 * M)) (2 * M)).indicator
            (fun _ => ENNReal.ofReal (4 * M * (M * (1 + 4 * M ^ 2)))) d := by
          refine lintegral_mono fun d => ?_
          by_cases hd : d ∈ Icc (-(2 * M)) (2 * M)
          · simp only [indicator_of_mem hd]
            have hd_abs : |d| ≤ 2 * M := abs_le.mpr hd
            have hL1 := corI_L1_and_plancherel hKm hM0 hnb θ d
            have hae_xi : AEMeasurable (fun ξ : ℝ => ENNReal.ofReal |corI K θ ξ d|) volume :=
              ENNReal.measurable_ofReal.comp_aemeasurable hL1.1.aemeasurable
            have hpull : (∫⁻ ξ : ℝ, ENNReal.ofReal (2 * |d| * |corI K θ ξ d|)) =
                ENNReal.ofReal (2 * |d|) * ∫⁻ ξ : ℝ, ENNReal.ofReal |corI K θ ξ d| := by
              rw [← lintegral_const_mul'' _ hae_xi]
              exact lintegral_congr fun ξ => ENNReal.ofReal_mul (by positivity)
            rw [hpull, ← ofReal_integral_eq_lintegral_ofReal hL1.1
                (Filter.Eventually.of_forall fun _ => abs_nonneg _),
              ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : 2 * |d| ≤ 4 * M := by linarith
            have h2 : (∫ ξ : ℝ, |corI K θ ξ d|) ≤ M * (1 + 4 * M ^ 2) := hL1.2.1
            exact mul_le_mul h1 h2 (integral_nonneg fun _ => abs_nonneg _) (by positivity)
          · simp only [indicator_of_notMem hd]
            have h0 : ∀ ξ : ℝ, ENNReal.ofReal (2 * |d| * |corI K θ ξ d|) = 0 := fun ξ => by
              simp [hI_zd ξ d hd]
            simp_rw [h0]; simp
      _ = ENNReal.ofReal (4 * M * (M * (1 + 4 * M ^ 2))) * volume (Icc (-(2 * M)) (2 * M)) := by
          rw [lintegral_indicator_const measurableSet_Icc]
  have hint : Integrable (fun r : ℝ × ℝ => 2 * |r.2| * |corI K θ r.1 r.2|) (volume.prod volume) := by
    refine ⟨hm_B.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : ∀ r : ℝ × ℝ, ‖2 * |r.2| * |corI K θ r.1 r.2|‖ₑ =
        ENNReal.ofReal (2 * |r.2| * |corI K θ r.1 r.2|) := fun r =>
      Real.enorm_eq_ofReal (by positivity)
    simp_rw [hnorm]
    refine hle.trans_lt ?_
    rw [Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  exact ⟨hint, hle⟩

private lemma rhs_sd_integrable {K : Set (ℝ × ℝ)} (hKm : MeasurableSet K) {M : ℝ} (hM0 : 0 ≤ M)
    (hnb : ∀ θ s u : ℝ, rotP θ s u ∈ K → s ∈ Icc (-M) M ∧ u ∈ Icc (-M) M) (θ : ℝ) :
    Integrable (fun q : ℝ × ℝ =>
      |q.1| * chordG K θ q.2 q.1 *
        (1 - (secW K θ (q.2 + 2 / q.1) + secW K θ (q.2 - 2 / q.1)) / (2 * secW K θ q.2)))
      (volume.prod volume) := by
  obtain ⟨hw_b, _, hg_b, hg_zs, hg_zd⟩ := secW_chordG_props hKm hM0 hnb
  have hw_m := secW_meas_all hKm
  have hg_m := chordG_meas_all hKm
  have hm_g : Measurable fun q : ℝ × ℝ => chordG K θ q.2 q.1 :=
    hg_m.comp ((measurable_const (a := θ) |>.prodMk measurable_snd).prodMk measurable_fst)
  have hm_w : Measurable fun q : ℝ × ℝ => secW K θ q.2 :=
    hw_m.comp (measurable_const (a := θ) |>.prodMk measurable_snd)
  have hm_wp : Measurable fun q : ℝ × ℝ => secW K θ (q.2 + 2 / q.1) :=
    hw_m.comp (measurable_const (a := θ) |>.prodMk (measurable_snd.add (measurable_const.div measurable_fst)))
  have hm_wm : Measurable fun q : ℝ × ℝ => secW K θ (q.2 - 2 / q.1) :=
    hw_m.comp (measurable_const (a := θ) |>.prodMk (measurable_snd.sub (measurable_const.div measurable_fst)))
  have hm_sd : Measurable fun q : ℝ × ℝ =>
      |q.1| * chordG K θ q.2 q.1 *
        (1 - (secW K θ (q.2 + 2 / q.1) + secW K θ (q.2 - 2 / q.1)) / (2 * secW K θ q.2)) :=
    ((continuous_abs.measurable.comp measurable_fst).mul hm_g).mul
      (measurable_const.sub ((hm_wp.add hm_wm).div (measurable_const.mul hm_w)))
  have hrect : Integrable
      ((Icc (-(2 * M)) (2 * M) ×ˢ Icc (-M) M).indicator (fun _ => (2 * M) * (4 * M)))
      (volume.prod volume) := by
    refine (integrableOn_const ?_).integrable_indicator (measurableSet_Icc.prod measurableSet_Icc)
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne
  refine hrect.mono' hm_sd.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
  rw [Real.norm_eq_abs]
  by_cases hq : q ∈ Icc (-(2 * M)) (2 * M) ×ˢ Icc (-M) M
  · simp only [indicator_of_mem hq]
    have hd_abs : |q.1| ≤ 2 * M := abs_le.mpr hq.1
    have hrew : |q.1| * chordG K θ q.2 q.1 *
        (1 - (secW K θ (q.2 + 2 / q.1) + secW K θ (q.2 - 2 / q.1)) / (2 * secW K θ q.2)) =
        |q.1| * (chordG K θ q.2 q.1 / secW K θ q.2) *
          (secW K θ q.2 - (secW K θ (q.2 + 2 / q.1) + secW K θ (q.2 - 2 / q.1)) / 2) := by
      by_cases hws : secW K θ q.2 = 0
      · have hgs : chordG K θ q.2 q.1 = 0 :=
          le_antisymm ((hg_b θ q.2 q.1).2.trans_eq hws) (hg_b θ q.2 q.1).1
        simp [hws, hgs]
      · field_simp [hws]
    have hdiv_nn : 0 ≤ chordG K θ q.2 q.1 / secW K θ q.2 :=
      div_nonneg (hg_b θ q.2 q.1).1 (hw_b θ q.2).1
    have hdiv_le1 : chordG K θ q.2 q.1 / secW K θ q.2 ≤ 1 := by
      by_cases hws : secW K θ q.2 = 0
      · simp [hws]
      · exact (div_le_one (lt_of_le_of_ne (hw_b θ q.2).1 (Ne.symm hws))).mpr (hg_b θ q.2 q.1).2
    rw [hrew, abs_mul, abs_mul, abs_abs, abs_of_nonneg hdiv_nn]
    have hw1 := (hw_b θ q.2).1; have hw2 := (hw_b θ q.2).2
    have hwp1 := (hw_b θ (q.2 + 2 / q.1)).1; have hwp2 := (hw_b θ (q.2 + 2 / q.1)).2
    have hwm1 := (hw_b θ (q.2 - 2 / q.1)).1; have hwm2 := (hw_b θ (q.2 - 2 / q.1)).2
    have hdiff : |secW K θ q.2 - (secW K θ (q.2 + 2 / q.1) + secW K θ (q.2 - 2 / q.1)) / 2| ≤ 4 * M := by
      rw [abs_le]; constructor <;> linarith
    have h1 : |q.1| * (chordG K θ q.2 q.1 / secW K θ q.2) ≤ 2 * M :=
      (mul_le_mul hd_abs hdiv_le1 hdiv_nn (by positivity)).trans_eq (mul_one _)
    exact mul_le_mul h1 hdiff (abs_nonneg _) (by positivity)
  · simp only [indicator_of_notMem hq]
    rw [mem_prod, not_and_or] at hq
    rcases hq with hd | hs
    · simp [hg_zd θ q.2 q.1 hd]
    · simp [hg_zs θ q.2 q.1 hs]

end OMA_mo_218508_R3_H2

theorem OMA.solution : OMA.R_mo_218508_R3.H2 := by
  intro K hK
  dsimp only
  intro Φ hΦ hsumΦ
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  obtain ⟨M, hM0, hnb⟩ := OMA_mo_218508_R3_H2.norm_bound_of_compact hK
  obtain ⟨_, _, hg_b, _, _⟩ := OMA_mo_218508_R3_H2.secW_chordG_props hKm hM0 hnb
  set μ : Measure (ℝ × (ℝ × ℝ)) := (volume.restrict (Ioc (0 : ℝ) π)).prod (volume.prod volume)
  set B : ℝ × (ℝ × ℝ) → ℝ := fun q => 2 * |q.2.2| * |OMA_mo_218508_R3_H2.corI K q.1 q.2.1 q.2.2|
  have hI_m := OMA_mo_218508_R3_H2.corI_meas_all hKm
  have hB_meas : Measurable B :=
    (measurable_const.mul (continuous_abs.measurable.comp (measurable_snd.comp measurable_snd))).mul
      (continuous_abs.measurable.comp hI_m)
  have hB_int : Integrable B μ := by
    refine ⟨hB_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : ∀ q : ℝ × (ℝ × ℝ), ‖B q‖ₑ = ENNReal.ofReal (B q) := fun q =>
      Real.enorm_eq_ofReal (by dsimp only [B]; positivity)
    simp_rw [hnorm]
    have hB_en : Measurable fun q : ℝ × (ℝ × ℝ) => ENNReal.ofReal (B q) :=
      ENNReal.measurable_ofReal.comp hB_meas
    rw [lintegral_prod _ hB_en.aemeasurable]
    calc (∫⁻ θ in Ioc (0 : ℝ) π, ∫⁻ r : ℝ × ℝ, ENNReal.ofReal (B (θ, r)) ∂(volume.prod volume))
        ≤ ∫⁻ _θ in Ioc (0 : ℝ) π,
            ENNReal.ofReal (4 * M * (M * (1 + 4 * M ^ 2))) * volume (Icc (-(2 * M)) (2 * M)) :=
          lintegral_mono fun θ => (OMA_mo_218508_R3_H2.dominator_slice_integrable hKm hM0 hnb θ).2
      _ = ENNReal.ofReal (4 * M * (M * (1 + 4 * M ^ 2))) * volume (Icc (-(2 * M)) (2 * M)) *
            volume (Ioc (0 : ℝ) π) := by rw [setLIntegral_const]
      _ < ⊤ := by
          rw [Real.volume_Icc, Real.volume_Ioc]
          exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
            ENNReal.ofReal_lt_top
  set mult : ℕ → ℝ → ℝ → ℝ := fun i ξ d => 4 * π * |ξ| * Φ i (d / (4 * π * |ξ|))
  set limMult : ℝ → ℝ → ℝ := fun ξ d => |d| * (1 - cos (4 * π * |ξ| / d))
  have hmult_nn : ∀ (i : ℕ) (ξ d : ℝ), 0 ≤ mult i ξ d := fun i ξ d =>
    mul_nonneg (by positivity) ((hΦ i).2.2.1 _)
  have hmult_hasSum : ∀ ξ d : ℝ, HasSum (fun i => mult i ξ d) (limMult ξ d) := by
    intro ξ d
    by_cases hξ : ξ = 0
    · subst hξ
      have h0 : ∀ i, mult i 0 d = 0 := fun i => by simp [mult]
      have hl : limMult 0 d = 0 := by simp [limMult]
      rw [hl]; simp [h0, hasSum_zero]
    · by_cases hd : d = 0
      · subst hd
        have h0 : ∀ i, mult i ξ 0 = 0 := fun i => by simp [mult, (hΦ i).2.1]
        have hl : limMult ξ 0 = 0 := by simp [limMult]
        rw [hl]; simp [h0, hasSum_zero]
      · have hbase := (hsumΦ (d / (4 * π * |ξ|))).mul_left (4 * π * |ξ|)
        have hcpos : 0 < 4 * π * |ξ| := by have : 0 < |ξ| := abs_pos.mpr hξ; positivity
        have heq : 4 * π * |ξ| * (|d / (4 * π * |ξ|)| * (1 - cos (1 / (d / (4 * π * |ξ|))))) =
            limMult ξ d := by
          dsimp only [limMult]
          rw [abs_div, abs_of_pos hcpos, one_div_div]
          field_simp [hcpos.ne']
        rwa [heq] at hbase
  have hlimMult_le : ∀ ξ d : ℝ, limMult ξ d ≤ 2 * |d| := fun ξ d => by
    dsimp only [limMult]
    have hcos : 1 - cos (4 * π * |ξ| / d) ≤ 2 := by linarith [neg_one_le_cos (4 * π * |ξ| / d)]
    exact (mul_le_mul_of_nonneg_left hcos (abs_nonneg _)).trans_eq (mul_comm _ _)
  set T : ℕ → ℝ × (ℝ × ℝ) → ℝ := fun i q =>
    mult i q.2.1 q.2.2 * OMA_mo_218508_R3_H2.corI K q.1 q.2.1 q.2.2
  set bnd : ℕ → ℝ × (ℝ × ℝ) → ℝ := fun i q =>
    mult i q.2.1 q.2.2 * |OMA_mo_218508_R3_H2.corI K q.1 q.2.1 q.2.2|
  set limT : ℝ × (ℝ × ℝ) → ℝ := fun q =>
    limMult q.2.1 q.2.2 * OMA_mo_218508_R3_H2.corI K q.1 q.2.1 q.2.2
  have hT_meas : ∀ i : ℕ, Measurable (T i) := fun i => by
    have hmΦ : Measurable (Φ i) := (hΦ i).1.continuous.measurable
    have hmξ : Measurable fun q : ℝ × (ℝ × ℝ) => 4 * π * |q.2.1| :=
      measurable_const.mul (continuous_abs.measurable.comp (measurable_fst.comp measurable_snd))
    have hmd : Measurable fun q : ℝ × (ℝ × ℝ) => q.2.2 := measurable_snd.comp measurable_snd
    exact (hmξ.mul (hmΦ.comp (hmd.div hmξ))).mul hI_m
  have hlimMult_m : Measurable fun q : ℝ × (ℝ × ℝ) => limMult q.2.1 q.2.2 := by
    have hmξ : Measurable fun q : ℝ × (ℝ × ℝ) => 4 * π * |q.2.1| :=
      measurable_const.mul (continuous_abs.measurable.comp (measurable_fst.comp measurable_snd))
    have hmd : Measurable fun q : ℝ × (ℝ × ℝ) => q.2.2 := measurable_snd.comp measurable_snd
    exact (continuous_abs.measurable.comp hmd).mul
      (measurable_const.sub (continuous_cos.measurable.comp (hmξ.div hmd)))
  have hT_int : ∀ i : ℕ, Integrable (T i) μ := fun i => by
    refine hB_int.mono' (hT_meas i).aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hmult_nn i q.2.1 q.2.2)]
    have h1 := le_hasSum (hmult_hasSum q.2.1 q.2.2) i (fun j _ => hmult_nn j q.2.1 q.2.2)
    exact mul_le_mul_of_nonneg_right (h1.trans (hlimMult_le q.2.1 q.2.2)) (abs_nonneg _)
  have hJ_eq : ∀ i : ℕ,
      (∫ θ in Ioc (0 : ℝ) π, ∫ ξ : ℝ, ∫ d : ℝ,
        (4 * π * |ξ| * Φ i (d / (4 * π * |ξ|))) * OMA_mo_218508_R3_H2.corI K θ ξ d) =
      ∫ q : ℝ × (ℝ × ℝ), T i q ∂μ := by
    intro i
    rw [integral_prod (T i) (hT_int i)]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
    have hint_r : Integrable (fun r : ℝ × ℝ => T i (θ, r)) (volume.prod volume) := by
      have hm_r : Measurable fun r : ℝ × ℝ => T i (θ, r) :=
        (hT_meas i).comp (OMA_mo_218508_R3_H2.measurable_slice_r θ)
      refine (OMA_mo_218508_R3_H2.dominator_slice_integrable hKm hM0 hnb θ).1.mono'
        hm_r.aestronglyMeasurable (Filter.Eventually.of_forall fun r => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hmult_nn i r.1 r.2)]
      have h1 := le_hasSum (hmult_hasSum r.1 r.2) i (fun j _ => hmult_nn j r.1 r.2)
      exact mul_le_mul_of_nonneg_right (h1.trans (hlimMult_le r.1 r.2)) (abs_nonneg _)
    rw [integral_prod (fun r : ℝ × ℝ => T i (θ, r)) hint_r]
  have hbnd_hasSum : ∀ q : ℝ × (ℝ × ℝ),
      HasSum (fun i => bnd i q) (limMult q.2.1 q.2.2 * |OMA_mo_218508_R3_H2.corI K q.1 q.2.1 q.2.2|) :=
    fun q => (hmult_hasSum q.2.1 q.2.2).mul_right |OMA_mo_218508_R3_H2.corI K q.1 q.2.1 q.2.2|
  have hlim_hasSum : ∀ q : ℝ × (ℝ × ℝ), HasSum (fun i => T i q) (limT q) :=
    fun q => (hmult_hasSum q.2.1 q.2.2).mul_right (OMA_mo_218508_R3_H2.corI K q.1 q.2.1 q.2.2)
  have hbnd_int : Integrable (fun q : ℝ × (ℝ × ℝ) => ∑' i, bnd i q) μ := by
    have htsum : ∀ q, (∑' i, bnd i q) =
        limMult q.2.1 q.2.2 * |OMA_mo_218508_R3_H2.corI K q.1 q.2.1 q.2.2| :=
      fun q => (hbnd_hasSum q).tsum_eq
    simp_rw [htsum]
    refine hB_int.mono' (hlimMult_m.mul (continuous_abs.measurable.comp hI_m)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => ?_)
    have hnn : 0 ≤ limMult q.2.1 q.2.2 := mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (cos_le_one _))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (abs_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hlimMult_le q.2.1 q.2.2) (abs_nonneg _)
  have hhasSum_mu : HasSum (fun i => ∫ q, T i q ∂μ) (∫ q, limT q ∂μ) :=
    hasSum_integral_of_dominated_convergence bnd
      (fun i => (hT_meas i).aestronglyMeasurable)
      (fun i => Filter.Eventually.of_forall fun q => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hmult_nn i q.2.1 q.2.2)])
      (Filter.Eventually.of_forall fun q => (hbnd_hasSum q).summable)
      hbnd_int
      (Filter.Eventually.of_forall hlim_hasSum)
  have hlim_int : Integrable limT μ := by
    refine hB_int.mono' (hlimMult_m.mul hI_m).aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
    have hnn : 0 ≤ limMult q.2.1 q.2.2 := mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (cos_le_one _))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right (hlimMult_le q.2.1 q.2.2) (abs_nonneg _)
  have hlim_eq_rhs :
      (∫ q : ℝ × (ℝ × ℝ), limT q ∂μ) =
        ∫ θ in Ioc (0 : ℝ) π, ∫ s : ℝ, ∫ d : ℝ,
          |d| * OMA_mo_218508_R3_H2.chordG K θ s d *
            (1 - (OMA_mo_218508_R3_H2.secW K θ (s + 2 / d) +
              OMA_mo_218508_R3_H2.secW K θ (s - 2 / d)) /
              (2 * OMA_mo_218508_R3_H2.secW K θ s)) := by
    rw [integral_prod limT hlim_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
    have hlim_r : Integrable (fun r : ℝ × ℝ => limT (θ, r)) (volume.prod volume) := by
      have hm_r : Measurable fun r : ℝ × ℝ => limT (θ, r) :=
        (hlimMult_m.mul hI_m).comp (OMA_mo_218508_R3_H2.measurable_slice_r θ)
      refine (OMA_mo_218508_R3_H2.dominator_slice_integrable hKm hM0 hnb θ).1.mono'
        hm_r.aestronglyMeasurable (Filter.Eventually.of_forall fun r => ?_)
      have hnn : 0 ≤ limMult r.1 r.2 := mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (cos_le_one _))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_right (hlimMult_le r.1 r.2) (abs_nonneg _)
    rw [integral_prod (fun r : ℝ × ℝ => limT (θ, r)) hlim_r, integral_integral_swap hlim_r]
    have hplanch : ∀ d : ℝ,
        (∫ ξ : ℝ, limT (θ, (ξ, d))) =
          ∫ s : ℝ, |d| * OMA_mo_218508_R3_H2.chordG K θ s d *
            (1 - (OMA_mo_218508_R3_H2.secW K θ (s + 2 / d) +
              OMA_mo_218508_R3_H2.secW K θ (s - 2 / d)) /
              (2 * OMA_mo_218508_R3_H2.secW K θ s)) := by
      intro d
      by_cases hd : d = 0
      · subst hd; simp [limT, limMult]
      · have hstep1 : (∫ ξ : ℝ, limT (θ, (ξ, d))) =
            |d| * ∫ ξ : ℝ, (1 - cos (2 * π * (2 / d) * ξ)) * OMA_mo_218508_R3_H2.corI K θ ξ d := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
          dsimp only [limT, limMult]
          rw [mul_assoc]
          have hcos_eq : cos (4 * π * |ξ| / d) = cos (2 * π * (2 / d) * ξ) := by
            rcases le_total 0 ξ with hξ | hξ
            · rw [abs_of_nonneg hξ]; congr 1; ring
            · rw [abs_of_nonpos hξ]
              have : 4 * π * (-ξ) / d = -(2 * π * (2 / d) * ξ) := by ring
              rw [this, Real.cos_neg]
          rw [hcos_eq]
        rw [hstep1, (OMA_mo_218508_R3_H2.corI_L1_and_plancherel hKm hM0 hnb θ d).2.2 (2 / d),
          ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
        by_cases hws : OMA_mo_218508_R3_H2.secW K θ s = 0
        · have hgs : OMA_mo_218508_R3_H2.chordG K θ s d = 0 :=
            le_antisymm ((hg_b θ s d).2.trans_eq hws) (hg_b θ s d).1
          simp [hws, hgs]
        · field_simp [hws]
    simp_rw [hplanch]
    exact integral_integral_swap (OMA_mo_218508_R3_H2.rhs_sd_integrable hKm hM0 hnb θ)
  change HasSum (fun i => ∫ θ in Ioc (0 : ℝ) π, ∫ ξ : ℝ, ∫ d : ℝ,
      (4 * π * |ξ| * Φ i (d / (4 * π * |ξ|))) * OMA_mo_218508_R3_H2.corI K θ ξ d)
    (∫ θ in Ioc (0 : ℝ) π, ∫ s : ℝ, ∫ d : ℝ,
      |d| * OMA_mo_218508_R3_H2.chordG K θ s d *
        (1 - (OMA_mo_218508_R3_H2.secW K θ (s + 2 / d) +
          OMA_mo_218508_R3_H2.secW K θ (s - 2 / d)) /
          (2 * OMA_mo_218508_R3_H2.secW K θ s)))
  simp_rw [hJ_eq]
  rwa [hlim_eq_rhs] at hhasSum_mu
