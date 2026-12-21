import OMAStatements.S_mo_230285
import Mathlib

namespace OMA.S_mo_230285.Proof

open MeasureTheory FourierTransform SchwartzMap
open scoped BoundedContinuousFunction ContDiff

/-- The radial weight `w(ξ) = (1 + ‖ξ‖^{3/2})⁻¹` on `ℝ^3`. -/
noncomputable def wReal (ξ : R3) : ℝ :=
  (1 + ‖ξ‖ ^ ((3 : ℝ) / 2))⁻¹

lemma wReal_pos (ξ : R3) : 0 < wReal ξ := by
  unfold wReal
  positivity

lemma wReal_le_one (ξ : R3) : wReal ξ ≤ 1 := by
  unfold wReal
  exact inv_le_one_of_one_le₀ (by linarith [Real.rpow_nonneg (norm_nonneg ξ) ((3 : ℝ) / 2)])

lemma continuous_wReal : Continuous wReal := by
  unfold wReal
  refine Continuous.inv₀ ?_ (fun ξ => by positivity)
  exact continuous_const.add (continuous_norm.rpow_const fun _ => Or.inr (by norm_num))

/-- The bounded continuous complex-valued weight `ξ ↦ (1 + ‖ξ‖^{3/2})⁻¹`. -/
noncomputable def wBCF : R3 →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ξ : R3 => (wReal ξ : ℂ))
    (Complex.continuous_ofReal.comp continuous_wReal)
    1
    (fun ξ => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (wReal_pos ξ)]
      exact wReal_le_one ξ)

/-- The weight `w` viewed as an element of `L^∞(ℝ^3, ℂ)`. -/
noncomputable def wLinf : Lp (α := R3) ℂ ⊤ volume :=
  wBCF.memLp_top.toLp _ (μ := volume)

/-- Multiplication by `w` as a bounded linear operator `L^2(ℝ^3) →L[ℂ] L^2(ℝ^3)`. -/
noncomputable def multW : L2R3 →L[ℂ] L2R3 :=
  LinearMap.mkContinuous
    { toFun := fun f => wLinf • f
      map_add' := fun f g => Lp.add_smul wLinf f g
      map_smul' := fun c f => (Lp.smul_comm c wLinf f).symm }
    ‖wLinf‖
    (fun f => Lp.norm_smul_le wLinf f)

lemma multW_coeFn_ae (f : L2R3) :
    (multW f : R3 → ℂ) =ᵐ[volume] fun ξ : R3 => (wReal ξ : ℂ) * (f : R3 → ℂ) ξ := by
  have h1 : (multW f : R3 → ℂ) =ᵐ[volume] ⇑wLinf • ⇑f := Lp.coeFn_lpSMul wLinf f
  have h2 : (wLinf : R3 → ℂ) =ᵐ[volume] fun ξ : R3 => (wReal ξ : ℂ) :=
    wBCF.memLp_top.coeFn_toLp
  filter_upwards [h1, h2] with ξ hξ1 hξ2
  rw [hξ1, Pi.smul_apply', hξ2, smul_eq_mul]

/-- The continuous linear map `(f, g) ↦ T₁(g) - T₂(w • 𝓕 f)` into `𝓢'(ℝ^3, ℂ)`. -/
noncomputable def diffT : (L2R3 × L1R3) →L[ℂ] 𝓢'(R3, ℂ) :=
  (Lp.toTemperedDistributionCLM ℂ volume 1).comp (ContinuousLinearMap.snd ℂ L2R3 L1R3) -
  ((Lp.toTemperedDistributionCLM ℂ volume 2).comp
    (multW.comp (Lp.fourierTransformₗᵢ R3 ℂ).toContinuousLinearEquiv.toContinuousLinearMap)).comp
    (ContinuousLinearMap.fst ℂ L2R3 L1R3)

/-- The closed subspace `X ⊆ L^2(ℝ^3) × L^1(ℝ^3)` given by `g = w • 𝓕 f` as tempered
distributions. -/
noncomputable def XSub : Submodule ℂ (L2R3 × L1R3) :=
  LinearMap.ker diffT.toLinearMap

lemma isClosed_XSub : IsClosed (XSub : Set (L2R3 × L1R3)) :=
  isClosed_eq diffT.continuous continuous_const

noncomputable instance : CompleteSpace XSub :=
  isClosed_XSub.completeSpace_coe

/-- The continuous linear embedding `X →L[ℂ] L^2(ℝ^3)` given by the first projection. -/
noncomputable def ιX : XSub →L[ℂ] L2R3 :=
  (ContinuousLinearMap.fst ℂ L2R3 L1R3).comp XSub.subtypeL

lemma mem_XSub_iff (p : L2R3 × L1R3) :
    p ∈ XSub ↔
      Lp.toTemperedDistributionCLM ℂ volume 1 p.2 =
        Lp.toTemperedDistributionCLM ℂ volume 2 (multW (𝓕 p.1)) := by
  change diffT p = 0 ↔ _
  simp only [diffT, FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', sub_eq_zero]
  rfl

lemma ιX_injective : Function.Injective ιX := by
  intro x y hxy
  have h1 : x.1.1 = y.1.1 := hxy
  have hx := (mem_XSub_iff x.1).mp x.2
  have hy := (mem_XSub_iff y.1).mp y.2
  have hT : Lp.toTemperedDistributionCLM ℂ volume 1 x.1.2 =
      Lp.toTemperedDistributionCLM ℂ volume 1 y.1.2 := by
    rw [hx, hy, h1]
  have hker : Function.Injective (Lp.toTemperedDistributionCLM (E := R3) ℂ volume 1) :=
    LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := volume) (p := 1))
  have h2 : x.1.2 = y.1.2 := hker hT
  exact Subtype.ext (Prod.ext h1 h2)

lemma ae_eq_of_toTemperedDistribution_eq (g : L1R3) (h : L2R3)
    (heq : Lp.toTemperedDistributionCLM ℂ volume 1 g =
           Lp.toTemperedDistributionCLM ℂ volume 2 h) :
    (g : R3 → ℂ) =ᵐ[volume] (h : R3 → ℂ) := by
  have hzero : (fun ξ : R3 => (g : R3 → ℂ) ξ - (h : R3 → ℂ) ξ) =ᵐ[volume] 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero
    · exact ((Lp.memLp g).locallyIntegrable le_rfl).sub
        ((Lp.memLp h).locallyIntegrable (by norm_num))
    · intro φ hφ_smooth hφ_cpt
      have hφ1 : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hφ_cpt.comp_left rfl
      have hφ2 : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := by fun_prop
      set ψ : 𝓢(R3, ℂ) := hφ1.toSchwartzMap hφ2
      have hψ_apply : ∀ ξ : R3, ψ ξ = (φ ξ : ℂ) := fun ξ => rfl
      have hint_g : Integrable (fun ξ : R3 => φ ξ • (g : R3 → ℂ) ξ) volume := by
        have hloc : LocallyIntegrable (g : R3 → ℂ) volume := (Lp.memLp g).locallyIntegrable le_rfl
        exact hloc.integrable_smul_left_of_hasCompactSupport hφ_smooth.continuous hφ_cpt
      have hint_h : Integrable (fun ξ : R3 => φ ξ • (h : R3 → ℂ) ξ) volume := by
        have hloc : LocallyIntegrable (h : R3 → ℂ) volume :=
          (Lp.memLp h).locallyIntegrable (by norm_num)
        exact hloc.integrable_smul_left_of_hasCompactSupport hφ_smooth.continuous hφ_cpt
      have hsub : (fun ξ : R3 => φ ξ • ((g : R3 → ℂ) ξ - (h : R3 → ℂ) ξ)) =
          fun ξ : R3 => φ ξ • (g : R3 → ℂ) ξ - φ ξ • (h : R3 → ℂ) ξ := by
        ext ξ
        exact smul_sub (φ ξ) ((g : R3 → ℂ) ξ) ((h : R3 → ℂ) ξ)
      rw [hsub, integral_sub hint_g hint_h]
      have hg_eval : ∫ ξ : R3, φ ξ • (g : R3 → ℂ) ξ =
          (Lp.toTemperedDistributionCLM ℂ volume 1 g) ψ := by
        rw [Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistribution_apply]
        exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
          dsimp only
          rw [hψ_apply, Complex.real_smul, smul_eq_mul])
      have hh_eval : ∫ ξ : R3, φ ξ • (h : R3 → ℂ) ξ =
          (Lp.toTemperedDistributionCLM ℂ volume 2 h) ψ := by
        rw [Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistribution_apply]
        exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
          dsimp only
          rw [hψ_apply, Complex.real_smul, smul_eq_mul])
      rw [hg_eval, hh_eval, heq, sub_self]
  filter_upwards [hzero] with ξ hξ
  exact sub_eq_zero.mp hξ

lemma satisfiesStar_ιX (x : XSub) : SatisfiesStar (ιX x) := by
  set fx : L2R3 := 𝓕 x.1.1
  have hT := (mem_XSub_iff x.1).mp x.2
  have hae1 : (x.1.2 : R3 → ℂ) =ᵐ[volume] (multW fx : R3 → ℂ) :=
    ae_eq_of_toTemperedDistribution_eq x.1.2 (multW fx) hT
  have hae2 : (multW fx : R3 → ℂ) =ᵐ[volume]
      fun ξ : R3 => (wReal ξ : ℂ) * (fx : R3 → ℂ) ξ :=
    multW_coeFn_ae fx
  have hint : Integrable (fun ξ : R3 => ‖(x.1.2 : R3 → ℂ) ξ‖) volume :=
    (memLp_one_iff_integrable.mp (Lp.memLp x.1.2)).norm
  refine hint.congr ?_
  filter_upwards [hae1, hae2] with ξ hξ1 hξ2
  rw [hξ1, hξ2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (wReal_pos ξ)]
  change wReal ξ * ‖(fx : R3 → ℂ) ξ‖ =
    ‖((𝓕 (ιX x) : L2R3) : R3 → ℂ) ξ‖ / (1 + ‖ξ‖ ^ ((3 : ℝ) / 2))
  unfold wReal
  rw [mul_comm, ← div_eq_mul_inv]
  rfl

lemma weight_sq_le (s : ℝ) (ξ : R3) :
    ((1 + ‖ξ‖ ^ 2) ^ (-(s / 2)) * wReal ξ) ^ 2 ≤
      4 * (1 + ‖ξ‖ ^ 2) ^ (-((3 : ℝ) / 2 + s)) := by
  have hpos1 : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  have hpos2 : (0 : ℝ) < 1 + ‖ξ‖ ^ ((3 : ℝ) / 2) := by positivity
  have hsq1 : ((1 + ‖ξ‖ ^ 2) ^ (-(s / 2))) ^ 2 = (1 + ‖ξ‖ ^ 2) ^ (-s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos1.le]
    congr 1
    ring
  have hsplit : (1 + ‖ξ‖ ^ 2) ^ (-((3 : ℝ) / 2 + s)) =
      (1 + ‖ξ‖ ^ 2) ^ (-((3 : ℝ) / 2)) * (1 + ‖ξ‖ ^ 2) ^ (-s) := by
    rw [← Real.rpow_add hpos1]
    congr 1
    ring
  rw [mul_pow, hsq1, hsplit, ← mul_assoc]
  have hpos_s : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ (-s) := Real.rpow_nonneg hpos1.le _
  rw [mul_comm ((1 + ‖ξ‖ ^ 2) ^ (-s))]
  refine mul_le_mul_of_nonneg_right ?_ hpos_s
  unfold wReal
  rw [inv_pow, Real.rpow_neg hpos1.le, ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  rw [one_mul]
  have htwo : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 4 := by
    calc
      (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ (2 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by norm_num
  by_cases ht : ‖ξ‖ ≤ 1
  · have hle2 : 1 + ‖ξ‖ ^ 2 ≤ 2 := by
      have : ‖ξ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ξ]
      linarith
    have hpow : (1 + ‖ξ‖ ^ 2) ^ ((3 : ℝ) / 2) ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow hpos1.le hle2 (by norm_num)
    have hge1 : (1 : ℝ) ≤ (1 + ‖ξ‖ ^ ((3 : ℝ) / 2)) ^ 2 := by
      have : (1 : ℝ) ≤ 1 + ‖ξ‖ ^ ((3 : ℝ) / 2) := by
        linarith [Real.rpow_nonneg (norm_nonneg ξ) ((3 : ℝ) / 2)]
      nlinarith
    nlinarith
  · push Not at ht
    have hle2t : 1 + ‖ξ‖ ^ 2 ≤ 2 * ‖ξ‖ ^ 2 := by
      have : (1 : ℝ) ≤ ‖ξ‖ ^ 2 := by nlinarith
      linarith
    have hpow : (1 + ‖ξ‖ ^ 2) ^ ((3 : ℝ) / 2) ≤ (2 * ‖ξ‖ ^ 2) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow hpos1.le hle2t (by norm_num)
    rw [Real.mul_rpow (by norm_num) (by positivity)] at hpow
    have ht3 : (‖ξ‖ ^ 2) ^ ((3 : ℝ) / 2) = (‖ξ‖ ^ ((3 : ℝ) / 2)) ^ 2 := by
      rw [← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul (norm_nonneg ξ),
        ← Real.rpow_natCast (‖ξ‖ ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul (norm_nonneg ξ)]
      congr 1
      ring
    have htle : (‖ξ‖ ^ ((3 : ℝ) / 2)) ^ 2 ≤ (1 + ‖ξ‖ ^ ((3 : ℝ) / 2)) ^ 2 := by
      have hnn : 0 ≤ ‖ξ‖ ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (norm_nonneg ξ) _
      nlinarith
    have hnn3 : 0 ≤ (‖ξ‖ ^ ((3 : ℝ) / 2)) ^ 2 := sq_nonneg _
    calc
      (1 + ‖ξ‖ ^ 2) ^ ((3 : ℝ) / 2) ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) * (‖ξ‖ ^ 2) ^ ((3 : ℝ) / 2) := hpow
      _ = (2 : ℝ) ^ ((3 : ℝ) / 2) * (‖ξ‖ ^ ((3 : ℝ) / 2)) ^ 2 := by rw [ht3]
      _ ≤ 4 * (‖ξ‖ ^ ((3 : ℝ) / 2)) ^ 2 := mul_le_mul_of_nonneg_right htwo hnn3
      _ ≤ 4 * (1 + ‖ξ‖ ^ ((3 : ℝ) / 2)) ^ 2 := mul_le_mul_of_nonneg_left htle (by norm_num)

lemma memLp_two_weight (s : ℝ) (hs : 0 < s) :
    MemLp (fun ξ : R3 => (1 + ‖ξ‖ ^ 2) ^ (-(s / 2)) * wReal ξ) 2 volume := by
  have hcont : Continuous (fun ξ : R3 => (1 + ‖ξ‖ ^ 2) ^ (-(s / 2)) * wReal ξ) := by
    refine Continuous.mul ?_ continuous_wReal
    exact (continuous_const.add (continuous_norm.pow 2)).rpow_const
      (fun ξ => Or.inl (by change (1 : ℝ) + ‖ξ‖ ^ 2 ≠ 0; positivity))
  rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
  have hdim : Module.finrank ℝ R3 < 2 * ((3 : ℝ) / 2 + s) := by
    rw [finrank_euclideanSpace_fin]
    norm_num
    linarith
  have hint_raw : Integrable (fun ξ : R3 => (1 + ‖ξ‖ ^ 2) ^ (-(2 * ((3 : ℝ) / 2 + s)) / 2))
      volume :=
    integrable_rpow_neg_one_add_norm_sq (E := R3) hdim
  have hexp : -(2 * ((3 : ℝ) / 2 + s)) / 2 = -((3 : ℝ) / 2 + s) := by ring
  have hint_dom : Integrable (fun ξ : R3 => 4 * (1 + ‖ξ‖ ^ 2) ^ (-((3 : ℝ) / 2 + s))) volume := by
    simpa only [hexp] using hint_raw.const_mul 4
  refine hint_dom.mono' (hcont.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact weight_sq_le s ξ

lemma mem_range_ιX_of_inSobolevH (s : ℝ) (hs : 0 < s) (f : L2R3) (hf : InSobolevH s f) :
    f ∈ Set.range ιX := by
  set ff : L2R3 := 𝓕 f
  have hf' : MemLp (fun ξ : R3 => ((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) • (ff : R3 → ℂ) ξ) 2 volume := hf
  have hv : MemLp (fun ξ : R3 => (1 + ‖ξ‖ ^ 2) ^ (-(s / 2)) * wReal ξ) 2 volume :=
    memLp_two_weight s hs
  have hprod : MemLp
      (fun ξ : R3 =>
        ((1 + ‖ξ‖ ^ 2) ^ (-(s / 2)) * wReal ξ) •
          (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) • (ff : R3 → ℂ) ξ))
      1 volume :=
    hf'.smul hv
  have hfun_eq :
      (fun ξ : R3 =>
        ((1 + ‖ξ‖ ^ 2) ^ (-(s / 2)) * wReal ξ) •
          (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) • (ff : R3 → ℂ) ξ)) =
      fun ξ : R3 => (wReal ξ : ℂ) * (ff : R3 → ℂ) ξ := by
    ext ξ
    rw [smul_smul]
    have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
    have hcancel : (1 + ‖ξ‖ ^ 2) ^ (-(s / 2)) * wReal ξ * (1 + ‖ξ‖ ^ 2) ^ (s / 2) = wReal ξ := by
      calc
        (1 + ‖ξ‖ ^ 2) ^ (-(s / 2)) * wReal ξ * (1 + ‖ξ‖ ^ 2) ^ (s / 2)
            = ((1 + ‖ξ‖ ^ 2) ^ (-(s / 2)) * (1 + ‖ξ‖ ^ 2) ^ (s / 2)) * wReal ξ := by ring
        _ = (1 + ‖ξ‖ ^ 2) ^ (-(s / 2) + s / 2) * wReal ξ := by rw [← Real.rpow_add hpos]
        _ = wReal ξ := by simp
    rw [hcancel, Complex.real_smul]
  rw [hfun_eq] at hprod
  set g : L1R3 := hprod.toLp _
  have hmem : (f, g) ∈ XSub := by
    rw [mem_XSub_iff]
    ext φ
    rw [Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistributionCLM_apply,
      Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    have hg_ae : (g : R3 → ℂ) =ᵐ[volume] fun ξ : R3 => (wReal ξ : ℂ) * (ff : R3 → ℂ) ξ :=
      hprod.coeFn_toLp
    have hm_ae : (multW ff : R3 → ℂ) =ᵐ[volume]
        fun ξ : R3 => (wReal ξ : ℂ) * (ff : R3 → ℂ) ξ :=
      multW_coeFn_ae ff
    filter_upwards [hg_ae, hm_ae] with ξ hξ1 hξ2
    rw [hξ1, hξ2]
  exact ⟨⟨(f, g), hmem⟩, rfl⟩

lemma continuousSMul_temperedDistribution : ContinuousSMul ℂ 𝓢'(R3, ℂ) := by
  refine ⟨?_⟩
  apply PointwiseConvergenceCLM.continuous_of_continuous_eval
  intro φ
  have heval : Continuous (fun T : 𝓢'(R3, ℂ) => T φ) := continuous_eval_const φ
  have hfun : (fun p : ℂ × 𝓢'(R3, ℂ) => (p.1 • p.2) φ) =
      fun p : ℂ × 𝓢'(R3, ℂ) => p.1 • p.2 φ := by
    ext p
    rfl
  rw [hfun]
  exact continuous_fst.smul (heval.comp continuous_snd)

end OMA.S_mo_230285.Proof

theorem OMA.solution : type_of% @OMA.S_mo_230285.main := by
  open OMA.S_mo_230285 OMA.S_mo_230285.Proof MeasureTheory SchwartzMap in
  refine ⟨XSub, inferInstance, inferInstance, inferInstance, ιX,
    ιX_injective, satisfiesStar_ιX, mem_range_ιX_of_inSobolevH, ?_⟩
  refine ⟨𝓢'(R3, ℂ), inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    continuousSMul_temperedDistribution, (Lp.toTemperedDistributionCLM ℂ volume 2).comp ιX,
    Lp.toTemperedDistributionCLM ℂ volume 1, ?_, ?_, ?_⟩
  · have h2 : Function.Injective (Lp.toTemperedDistributionCLM (E := R3) ℂ volume 2) :=
      LinearMap.ker_eq_bot.mp
        (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := volume) (p := 2))
    exact h2.comp ιX_injective
  · exact LinearMap.ker_eq_bot.mp
      (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := volume) (p := 1))
  · intro x g hae
    ext φ
    simp only [ContinuousLinearMap.comp_apply, Lp.toTemperedDistributionCLM_apply,
      Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [hae] with ξ hξ
    rw [hξ]
