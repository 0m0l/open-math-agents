import OMAStatements.S_mo_383492
import Mathlib

namespace OMA_H_O
open UpperHalfPlane hiding I
open Complex Filter Topology ModularForm
open scoped Manifold ModularForm MatrixGroups

lemma tendsD {F : ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) (hb : IsBoundedAtImInfty F) :
    Tendsto (Derivative.normalizedDerivOfComplex F) atImInfty (𝓝 0) := by
  have key : IsZeroAtImInfty (fun z : ℍ => deriv (F ∘ ofComplex) z) := by
    rw [isZeroAtImInfty_iff]
    obtain ⟨M, A, hM⟩ := isBoundedAtImInfty_iff.mp hb
    intro ε hε
    refine ⟨max (2 * |A|) (2 * |M| / ε), fun z hz => ?_⟩
    have h1 := (le_max_left _ _).trans hz
    have h2 := (le_max_right _ _).trans hz
    have hz0 : 0 < z.im := z.im_pos
    have hd := UpperHalfPlane.mdifferentiable_iff.mp hF
    have him : ∀ w ∈ Metric.closedBall (z : ℂ) (z.im / 2), z.im / 2 ≤ w.im := by
      intro w hw
      have h3 := (Complex.abs_im_le_norm (w - z)).trans (mem_closedBall_iff_norm.mp hw)
      have h4 := (abs_le.mp h3).1
      simp only [Complex.sub_im, UpperHalfPlane.coe_im] at h4
      linarith
    have hc : DiffContOnCl ℂ (F ∘ ofComplex) (Metric.ball (z : ℂ) (z.im / 2)) := by
      apply DifferentiableOn.diffContOnCl_ball (U := upperHalfPlaneSet) hd
      intro w hw
      have := him w hw
      change 0 < w.im
      linarith
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (C := |M|) (half_pos hz0) hc (by
      intro w hw
      have h5 := him w (Metric.sphere_subset_closedBall hw)
      have h6 : 0 < w.im := by linarith
      simp only [Function.comp_apply, ofComplex_apply_of_im_pos h6]
      refine (hM ⟨w, h6⟩ ?_).trans (le_abs_self M)
      change A ≤ w.im
      linarith [le_abs_self A])
    refine this.trans ?_
    rw [div_le_iff₀ (half_pos hz0)]
    rw [div_le_iff₀ hε] at h2
    linarith
  have := Tendsto.const_mul (2 * (Real.pi : ℂ) * I)⁻¹ key
  rw [mul_zero] at this
  exact this

lemma tendsE2 : Tendsto EisensteinSeries.E2 atImInfty (𝓝 1) := by
  let q : ℍ → ℂ := fun τ => Function.Periodic.qParam 1 τ
  have hq0 : ∀ τ, q τ ≠ 0 := fun τ => Function.Periodic.qParam_ne_zero _
  have hb : IsBoundedAtImInfty (fun τ : ℍ => (EisensteinSeries.E2 τ - 1) / q τ) := by
    refine isBoundedAtImInfty_of_hasSum_qExpansion (h := 1)
      (c := fun m : ℕ => (-24 * (ArithmeticFunction.sigma 1 (m+1) : ℂ))) one_pos fun τ => ?_
    have h := (hasSum_nat_add_iff' 1).mpr (EisensteinSeries.hasSum_qExpansion_E2 (z := τ))
    have h2 := h.div_const (q τ)
    convert! h2 using 1
    · ext m
      have : q τ = cexp (2 * Real.pi * I * τ) := by simp [q, Function.Periodic.qParam]
      have h0 := hq0 τ
      change _ • (q τ) ^ m = _
      rw [← this]
      simp only [smul_eq_mul, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
      field_simp
      try ring
    · simp
  have hq : Tendsto q atImInfty (𝓝 0) := qParam_tendsto_atImInfty one_pos
  have h := hb.mul_isLittleO ((Asymptotics.isLittleO_one_iff ℝ).mpr hq)
  have h2 : Tendsto (fun τ : ℍ => (EisensteinSeries.E2 τ - 1) / q τ * q τ) atImInfty (𝓝 0) := by
    refine (Asymptotics.isLittleO_one_iff ℝ).mp ?_
    simpa using h
  have h3 := h2.add_const 1
  simpa [div_mul_cancel₀ _ (hq0 _)] using h3

lemma tendsF {k : ℤ} (f : ModularForm 𝒮ℒ k) (h : (qExpansion 1 f).coeff 0 = 1) :
    Tendsto f atImInfty (𝓝 1) := by
  have hanal := ModularFormClass.analyticAt_cuspFunction_zero f one_pos one_mem_strictPeriods_SL
  have hper := SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL
  rw [← h, qExpansion_coeff_zero one_pos hanal hper, ← cuspFunction_apply_zero one_pos hanal hper]
  exact (hanal.continuousAt.tendsto.comp (qParam_tendsto_atImInfty one_pos)).congr
    (fun τ ↦ SlashInvariantFormClass.eq_cuspFunction f τ one_mem_strictPeriods_SL one_ne_zero)

lemma van {k : ℤ} (hk : k < 12) (f : ModularForm 𝒮ℒ k) (h : Tendsto f atImInfty (𝓝 0)) :
    f = 0 := by
  have h0 : (qExpansion 1 f).coeff 0 = 0 := by
    rw [qExpansion_coeff_zero one_pos
      (ModularFormClass.analyticAt_cuspFunction_zero f one_pos one_mem_strictPeriods_SL)
      (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL)]
    exact h.limUnder_eq
  have := rank_zero_iff_forall_zero.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve hk)
    (toCuspForm f h0)
  ext z
  exact DFunLike.congr_fun this z

lemma ram {k l : ℤ} (hl : l = k + 2) (hk : l < 12) (f : ModularForm 𝒮ℒ k)
    (g : ModularForm 𝒮ℒ l) (hf : Tendsto f atImInfty (𝓝 1)) (hg : Tendsto g atImInfty (𝓝 1))
    (z : ℍ) : Derivative.normalizedDerivOfComplex f z =
      (k : ℂ) * 12⁻¹ * (EisensteinSeries.E2 z * f z - g z) := by
  subst hl
  have hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (f : ℍ → ℂ) := f.holo'
  have ht : Tendsto (Derivative.serreDerivative k f) atImInfty (𝓝 (-((k : ℂ) * 12⁻¹))) := by
    have := (tendsD hF (hf.isBigO_one ℝ)).sub ((tendsE2.const_mul ((k : ℂ) * 12⁻¹)).mul hf)
    simpa using! this
  have hs : ∀ γ : SL(2, ℤ), Derivative.serreDerivative k f ∣[k + 2] γ =
      Derivative.serreDerivative k f := fun γ =>
    Derivative.serreDerivative_slash_invariant hF (f.slash_action_eq' _ ⟨γ, rfl⟩)
  let S : ModularForm 𝒮ℒ (k + 2) :=
    { toFun := Derivative.serreDerivative k f
      slash_action_eq' := fun _ ⟨γ, hγ⟩ ↦ hγ ▸ hs γ
      holo' := Derivative.serreDerivative_mdifferentiable k hF
      bdd_at_cusps' := fun {c} hc => by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        rw [hs γ]
        exact ht.isBigO_one ℝ }
  have h0 := van hk (S + ((k : ℂ) * 12⁻¹) • g) (by
    have := ht.add (hg.const_mul ((k : ℂ) * 12⁻¹))
    simpa using! this)
  have h1 : Derivative.serreDerivative k f z + ((k : ℂ) * 12⁻¹) * g z = 0 :=
    DFunLike.congr_fun h0 z
  rw [Derivative.serreDerivative_apply] at h1
  linear_combination h1

lemma t4 : Tendsto (E₄ : ℍ → ℂ) atImInfty (𝓝 1) :=
  tendsF _ (EisensteinSeries.E_qExpansion_coeff_zero _ ⟨2, rfl⟩)
lemma t6 : Tendsto (E₆ : ℍ → ℂ) atImInfty (𝓝 1) :=
  tendsF _ (EisensteinSeries.E_qExpansion_coeff_zero _ ⟨3, rfl⟩)

lemma r4 (τ : ℍ) : Derivative.normalizedDerivOfComplex (ModularForm.E₄ : ℍ → ℂ) τ =
        (EisensteinSeries.E2 τ * ModularForm.E₄ τ - ModularForm.E₆ τ) / 3 := by
  have := ram (k := 4) (l := 6) (by norm_num) (by norm_num) E₄ E₆ t4 t6 τ
  rw [this]; push_cast; ring

lemma r6 (τ : ℍ) : Derivative.normalizedDerivOfComplex (ModularForm.E₆ : ℍ → ℂ) τ =
        (EisensteinSeries.E2 τ * ModularForm.E₆ τ - ModularForm.E₄ τ ^ 2) / 2 := by
  have := ram (k := 6) (l := 4 + 4) (by norm_num) (by norm_num) E₆ (ModularForm.mul E₄ E₄) t6
    (by simpa using! t4.mul t4) τ
  rw [this]
  change _ * (_ - E₄ τ * E₄ τ) = _
  push_cast; ring

lemma rD (τ : ℍ) : Derivative.normalizedDerivOfComplex ModularForm.discriminant τ =
        EisensteinSeries.E2 τ * ModularForm.discriminant τ := by
  have hd := differentiableAt_eta_of_mem_upperHalfPlaneSet τ.2
  have he : ModularForm.eta (τ : ℂ) ≠ 0 := eta_ne_zero τ.2
  have h := logDeriv_eta_eq_E2 τ
  rw [logDeriv_apply, div_eq_iff he] at h
  have hE : (ModularForm.discriminant ∘ ofComplex) =ᶠ[𝓝 (τ : ℂ)] fun z => ModularForm.eta z ^ 24 := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.2] with z hz
    simp [ModularForm.discriminant, ofComplex_apply_of_im_pos hz]
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [Derivative.normalizedDerivOfComplex, hE.deriv_eq, (hd.hasDerivAt.fun_pow 24).deriv, h,
    ModularForm.discriminant]
  field_simp
  norm_num
  try ring

end OMA_H_O

open UpperHalfPlane hiding I
open scoped Manifold ModularForm MatrixGroups

theorem OMA.solution : type_of% @OMA.S_mo_383492.main := by
  have he : ∀ τ : ℍ, ModularForm.eta (τ : ℂ) ≠ 0 := fun τ => ModularForm.eta_ne_zero τ.2
  refine ⟨OMA_H_O.r4, OMA_H_O.r6, OMA_H_O.rD, he, fun τ => ?_, ?_⟩
  · rw [OMA_H_O.r4]
    have := he τ
    field_simp
    ring
  · have h1 := Derivative.normalizedDerivOfComplex_mdifferentiable
      (F := (ModularForm.E₄ : ℍ → ℂ)) ModularForm.E₄.holo'
    rw [UpperHalfPlane.mdifferentiable_iff] at h1 ⊢
    have h2 : DifferentiableOn ℂ (fun z => 240 * ModularForm.eta z ^ 10) upperHalfPlaneSet :=
      fun z hz => (((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz).pow
        10).const_mul 240).differentiableWithinAt
    refine (h1.div h2 fun z hz => mul_ne_zero (by norm_num)
      (pow_ne_zero _ (ModularForm.eta_ne_zero hz))).congr fun z hz => ?_
    simp [ofComplex_apply_of_im_pos hz]
