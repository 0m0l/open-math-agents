import OMAStatements.S_mo_383492
import Mathlib

open UpperHalfPlane hiding I
open Complex Filter Topology
open scoped Manifold ModularForm MatrixGroups Real

namespace OMA_Helpers

lemma tendsto_of_hasSum {f : ℍ → ℂ} {c : ℕ → ℂ}
    (hf : ∀ τ : ℍ, HasSum (fun m ↦ c m • Function.Periodic.qParam 1 τ ^ m) (f τ)) :
    Tendsto f atImInfty (𝓝 (c 0)) := by
  have hb : IsBoundedAtImInfty
      (fun τ : ℍ ↦ (f τ - c 0) * (Function.Periodic.qParam 1 τ)⁻¹) := by
    refine isBoundedAtImInfty_of_hasSum_qExpansion (c := fun m ↦ c (m + 1)) one_pos fun τ ↦ ?_
    have h := ((hasSum_nat_add_iff' 1).mpr (hf τ)).mul_right (Function.Periodic.qParam 1 τ)⁻¹
    have hq : Function.Periodic.qParam 1 (τ : ℂ) ≠ 0 := Function.Periodic.qParam_ne_zero _
    convert! h using 1
    · funext m
      simp only [smul_eq_mul, pow_succ]
      field_simp
    · simp
  have hb' : (fun τ : ℍ ↦ (f τ - c 0) * (Function.Periodic.qParam 1 τ)⁻¹) =O[atImInfty]
      (fun _ ↦ (1 : ℝ)) := hb
  have h0 := hb'.mul_isLittleO
    ((Asymptotics.isLittleO_one_iff ℝ).mpr (qParam_tendsto_atImInfty one_pos))
  simp only [mul_one] at h0
  have h1 := ((Asymptotics.isLittleO_one_iff ℝ).mp h0).add_const (c 0)
  rw [zero_add] at h1
  refine h1.congr fun τ ↦ ?_
  have hq : Function.Periodic.qParam 1 (τ : ℂ) ≠ 0 := Function.Periodic.qParam_ne_zero _
  field_simp
  ring

lemma D_zero {F : ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) (hb : IsBoundedAtImInfty F) :
    Tendsto (Derivative.normalizedDerivOfComplex F) atImInfty (𝓝 0) := by
  obtain ⟨M, A, hM⟩ := isBoundedAtImInfty_iff.mp hb
  have him : Tendsto UpperHalfPlane.im atImInfty atTop := tendsto_comap
  have hlim : Tendsto (fun z : ℍ ↦ ‖(2 * π * I : ℂ)⁻¹‖ * (M / (z.im / 2))) atImInfty (𝓝 0) := by
    simpa using ((him.atTop_div_const two_pos).const_div_atTop M).const_mul ‖(2 * π * I : ℂ)⁻¹‖
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [him.eventually_ge_atTop (2 * A)] with z hz
  rw [Derivative.normalizedDerivOfComplex, norm_mul]
  have hzp := z.im_pos
  have key : ∀ w ∈ Metric.closedBall (z : ℂ) (z.im / 2), z.im / 2 ≤ w.im := by
    intro w hw
    have h1 := (Complex.abs_im_le_norm (w - z)).trans (by simpa [dist_eq_norm] using hw)
    rw [Complex.sub_im, UpperHalfPlane.coe_im] at h1
    linarith [(abs_le.mp h1).1]
  gcongr
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) ?_ ?_
  · refine DifferentiableOn.diffContOnCl ?_
    refine (UpperHalfPlane.mdifferentiable_iff.mp hF).mono fun w hw ↦ ?_
    have := key w (Metric.closure_ball_subset_closedBall hw)
    show 0 < w.im
    linarith
  · intro w hw
    have h1 := key w (Metric.sphere_subset_closedBall hw)
    have h2 : 0 < w.im := by linarith
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos h2]
    exact hM _ (by show A ≤ w.im; linarith)

lemma E2_lim : Tendsto EisensteinSeries.E2 atImInfty (𝓝 1) := by
  have := tendsto_of_hasSum (f := EisensteinSeries.E2) fun τ ↦ by
    simpa only [Function.Periodic.qParam, ofReal_one, div_one] using
      EisensteinSeries.hasSum_qExpansion_E2 (z := τ)
  simpa using this

lemma E_lim {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) :
    Tendsto (ModularForm.E hk) atImInfty (𝓝 1) := by
  have := tendsto_of_hasSum (f := ModularForm.E hk) fun τ ↦
    hasSum_qExpansion one_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex _ one_mem_strictPeriods_SL)
      (ModularFormClass.holo _) (ModularFormClass.bdd_at_infty _) τ
  rwa [EisensteinSeries.E_qExpansion_coeff_zero hk hk2] at this

lemma serre_lim {k : ℤ} (f : ModularForm 𝒮ℒ k) (hf : Tendsto f atImInfty (𝓝 1)) :
    Tendsto (Derivative.serreDerivative k f) atImInfty (𝓝 (-(k * 12⁻¹ : ℂ))) := by
  have h := (D_zero (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f)).sub
    ((E2_lim.const_mul (k * 12⁻¹ : ℂ)).mul hf)
  simpa using h

noncomputable def serreMF {k : ℤ} (f : ModularForm 𝒮ℒ k) (hf : Tendsto f atImInfty (𝓝 1)) :
    ModularForm 𝒮ℒ (k + 2) where
  toFun := Derivative.serreDerivative k f
  slash_action_eq' := by
    rintro _ ⟨γ, rfl⟩
    exact Derivative.serreDerivative_slash_invariant (ModularFormClass.holo f)
      (f.slash_action_eq' _ ⟨γ, rfl⟩)
  holo' := Derivative.serreDerivative_mdifferentiable _ (ModularFormClass.holo f)
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    have := Derivative.serreDerivative_slash_invariant (γ := γ) (ModularFormClass.holo f)
      (f.slash_action_eq' _ ⟨γ, rfl⟩)
    rw [this]
    exact (serre_lim f hf).isBigO_one ℝ

lemma serre_eq {k : ℤ} (f : ModularForm 𝒮ℒ k) (hf : Tendsto f atImInfty (𝓝 1))
    (g : ModularForm 𝒮ℒ (k + 2)) (hg : Tendsto g atImInfty (𝓝 1))
    (hr : Module.rank ℂ (ModularForm 𝒮ℒ (k + 2)) = 1) (z : ℍ) :
    Derivative.normalizedDerivOfComplex f z =
      k * 12⁻¹ * (EisensteinSeries.E2 z * f z - g z) := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact one_ne_zero (tendsto_nhds_unique hg (tendsto_const_nhds (x := (0 : ℂ))))
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' g hg0).mp
    (Module.rank_eq_one_iff_finrank_eq_one.mp hr) (serreMF f hf)
  have hc' : ∀ z, c * g z = Derivative.serreDerivative k f z := fun z ↦ DFunLike.congr_fun hc z
  have hcv : c = -(k * 12⁻¹ : ℂ) := by
    refine tendsto_nhds_unique ?_ (serre_lim f hf)
    simpa using (hg.const_mul c).congr hc'
  have h := hc' z
  rw [Derivative.serreDerivative_apply, hcv] at h
  linear_combination -h

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_383492.main := by
  have h4 := E_lim (k := 4) (by norm_num) ⟨2, rfl⟩
  have h6 := E_lim (k := 6) (by norm_num) ⟨3, rfl⟩
  have hη : ∀ τ : ℍ, ModularForm.eta (τ : ℂ) ≠ 0 := fun τ ↦ ModularForm.eta_ne_zero τ.2
  have H4 : ∀ τ : ℍ, Derivative.normalizedDerivOfComplex (ModularForm.E₄ : ℍ → ℂ) τ =
      (EisensteinSeries.E2 τ * ModularForm.E₄ τ - ModularForm.E₆ τ) / 3 := fun τ ↦ by
    have := serre_eq (k := 4) ModularForm.E₄ h4 ModularForm.E₆ h6
      ModularForm.levelOne_weight_six_rank_one τ
    rw [this]; push_cast; ring
  refine ⟨H4, fun τ ↦ ?_, fun τ ↦ ?_, hη, fun τ ↦ ?_, ?_⟩
  · have hr : Module.rank ℂ (ModularForm 𝒮ℒ (6 + 2)) = 1 := by
      have := ModularForm.dimension_level_one 8 (by decide)
      simpa [Nat.ModEq] using this
    have := serre_eq (k := 6) ModularForm.E₆ h6
      (ModularForm.mcast (by norm_num) (ModularForm.E₄.mul ModularForm.E₄))
      (by simpa using! h4.mul h4) hr τ
    rw [this]
    change _ * (_ - ModularForm.E₄ τ * ModularForm.E₄ τ) = _
    push_cast; ring
  · have hd := ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet τ.2
    have he : (ModularForm.discriminant ∘ ofComplex) =ᶠ[𝓝 (τ : ℂ)]
        fun w ↦ ModularForm.eta w ^ 24 := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.2] with w hw
      simp [ModularForm.discriminant, ofComplex_apply_of_im_pos hw]
    have hl := ModularForm.logDeriv_eta_eq_E2 τ
    rw [logDeriv_apply, div_eq_iff (hη τ)] at hl
    rw [Derivative.normalizedDerivOfComplex, he.deriv_eq, deriv_fun_pow hd, hl,
      ModularForm.discriminant]
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    norm_num
    ring
  · rw [H4]
    have := hη τ
    field_simp
    ring
  · have hD := Derivative.normalizedDerivOfComplex_mdifferentiable
      (ModularFormClass.holo ModularForm.E₄)
    rw [UpperHalfPlane.mdifferentiable_iff] at hD ⊢
    have hE : DifferentiableOn ℂ (fun w ↦ 240 * ModularForm.eta w ^ 10) upperHalfPlaneSet :=
      fun w hw ↦ (((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hw).pow
        10).const_mul 240).differentiableWithinAt
    refine (hD.div hE fun w hw ↦ ?_).congr fun w hw ↦ ?_
    · exact mul_ne_zero (by norm_num) (pow_ne_zero _ (ModularForm.eta_ne_zero hw))
    · simp [ofComplex_apply_of_im_pos hw]
