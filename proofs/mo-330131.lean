import OMAStatements.S_mo_330131
import Mathlib

namespace OMA.S_mo_330131.DisproofAux

open Complex Filter Function ModularForm UpperHalfPlane
open scoped MatrixGroups Topology

private lemma jInvariant_SL2Z_invariant (γ : SL(2, ℤ)) (τ : ℍ) :
    jInvariant (γ • τ) = jInvariant τ := by
  have hE4 : (ModularForm.E₄ : ℍ → ℂ) ∣[(4 : ℤ)] γ = ModularForm.E₄ :=
    ModularForm.E₄.slash_action_eq' _ (MonoidHom.mem_range.mpr ⟨γ, rfl⟩)
  have hΔ : (CuspForm.discriminant : ℍ → ℂ) ∣[(12 : ℤ)] γ = CuspForm.discriminant :=
    CuspForm.discriminant.slash_action_eq' _ (MonoidHom.mem_range.mpr ⟨γ, rfl⟩)
  have hE4_τ := congr_fun hE4 τ
  have hΔ_τ := congr_fun hΔ τ
  simp only [SL_slash_apply, CuspForm.coe_discriminant, zpow_neg, zpow_ofNat] at hE4_τ hΔ_τ
  have hd : (denom γ τ : ℂ) ≠ 0 := denom_ne_zero γ τ
  have hE4' : ModularForm.E₄ (γ • τ) = ModularForm.E₄ τ * (denom γ τ : ℂ) ^ 4 := by
    calc ModularForm.E₄ (γ • τ)
        = (ModularForm.E₄ (γ • τ) * ((denom γ τ : ℂ) ^ 4)⁻¹) * (denom γ τ : ℂ) ^ 4 := by
          field_simp [hd]
      _ = ModularForm.E₄ τ * (denom γ τ : ℂ) ^ 4 := by rw [hE4_τ]
  have hΔ' : ModularForm.discriminant (γ • τ) =
      ModularForm.discriminant τ * (denom γ τ : ℂ) ^ 12 := by
    calc ModularForm.discriminant (γ • τ)
        = (ModularForm.discriminant (γ • τ) * ((denom γ τ : ℂ) ^ 12)⁻¹) *
            (denom γ τ : ℂ) ^ 12 := by
          field_simp [hd]
      _ = ModularForm.discriminant τ * (denom γ τ : ℂ) ^ 12 := by rw [hΔ_τ]
  unfold jInvariant
  rw [hE4', hΔ']
  have hΔ_ne : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
  field_simp [hd, hΔ_ne]

private lemma jInvariant_analyticOnNhd :
    AnalyticOnNhd ℂ (jInvariant ∘ UpperHalfPlane.ofComplex) UpperHalfPlane.upperHalfPlaneSet := by
  have hE4 : AnalyticOnNhd ℂ ((ModularForm.E₄ : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex)
      UpperHalfPlane.upperHalfPlaneSet :=
    (UpperHalfPlane.mdifferentiable_iff.mp ModularForm.E₄.holo').analyticOnNhd
      UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hΔ : AnalyticOnNhd ℂ (ModularForm.discriminant ∘ UpperHalfPlane.ofComplex)
      UpperHalfPlane.upperHalfPlaneSet := by
    have h := (UpperHalfPlane.mdifferentiable_iff.mp CuspForm.discriminant.holo').analyticOnNhd
      UpperHalfPlane.isOpen_upperHalfPlaneSet
    simpa [CuspForm.coe_discriminant] using h
  intro z hz
  exact ((hE4 z hz).pow 3).div (hΔ z hz) (ModularForm.discriminant_ne_zero _)

private lemma periodic_one_of_SL2Z_invariant {g : ℍ → ℂ}
    (hg : ∀ γ : SL(2, ℤ), ∀ τ : ℍ, g (γ • τ) = g τ) :
    Function.Periodic (g ∘ UpperHalfPlane.ofComplex) (1 : ℝ) := by
  intro z
  simp only [Function.comp_apply, Complex.ofReal_one]
  by_cases hz : 0 < z.im
  · have hz1 : 0 < (z + 1).im := by simpa using hz
    have hT := hg ModularGroup.T ⟨z, hz⟩
    have hsmul : ModularGroup.T • (⟨z, hz⟩ : ℍ) = ⟨z + 1, hz1⟩ := by
      rw [UpperHalfPlane.modular_T_smul]
      ext
      simp [add_comm]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz1,
      UpperHalfPlane.ofComplex_apply_of_im_pos hz, ← hsmul, hT]
  · have hz1 : ¬ 0 < (z + 1).im := by simpa using hz
    rw [UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hz1),
      UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hz)]

private lemma jInvariant_sq_cusp_meromorphic :
    MeromorphicAt (UpperHalfPlane.cuspFunction (1 : ℝ) (fun τ => jInvariant τ ^ 2)) 0 := by
  have hE4_an : AnalyticAt ℂ (UpperHalfPlane.cuspFunction (1 : ℝ) (ModularForm.E₄ : ℍ → ℂ)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₄ zero_lt_one
      one_mem_strictPeriods_SL
  have hΔ_an : AnalyticAt ℂ (UpperHalfPlane.cuspFunction (1 : ℝ) ModularForm.discriminant) 0 := by
    have h := ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant zero_lt_one
      one_mem_strictPeriods_SL
    simpa [CuspForm.coe_discriminant] using h
  have hmer : MeromorphicAt
      (fun q => (UpperHalfPlane.cuspFunction (1 : ℝ) (ModularForm.E₄ : ℍ → ℂ) q ^ 3 /
        UpperHalfPlane.cuspFunction (1 : ℝ) ModularForm.discriminant q) ^ 2) 0 :=
    ((hE4_an.meromorphicAt.pow 3).div hΔ_an.meromorphicAt).pow 2
  refine hmer.congr ?_
  rw [eventuallyEq_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with q hq hq0
  have hq_norm : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq
  have hq_ne : q ≠ 0 := by simpa using hq0
  have him : 0 < (Function.Periodic.invQParam 1 q).im :=
    Function.Periodic.im_invQParam_pos_of_norm_lt_one zero_lt_one hq_norm hq_ne
  let τ : ℍ := ⟨Function.Periodic.invQParam 1 q, him⟩
  have hqτ : Function.Periodic.qParam 1 τ = q :=
    Function.Periodic.qParam_right_inv one_ne_zero hq_ne
  have hf_per : Function.Periodic ((fun τ => jInvariant τ ^ 2) ∘ UpperHalfPlane.ofComplex) (1 : ℝ) :=
    periodic_one_of_SL2Z_invariant (fun γ z => by rw [jInvariant_SL2Z_invariant])
  have h1 := SlashInvariantFormClass.eq_cuspFunction ModularForm.E₄ τ
    one_mem_strictPeriods_SL one_ne_zero
  have h2 := SlashInvariantFormClass.eq_cuspFunction CuspForm.discriminant τ
    one_mem_strictPeriods_SL one_ne_zero
  have h3 := UpperHalfPlane.eq_cuspFunction (h := 1) (f := fun τ => jInvariant τ ^ 2) τ
    one_ne_zero hf_per
  simp only [CuspForm.coe_discriminant] at h2
  rw [hqτ] at h1 h2 h3
  rw [h1, h2, h3]
  rfl

private lemma jInvariant_sq_isModularFunction :
    IsModularFunction 1 (fun τ => jInvariant τ ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · have han : AnalyticOnNhd ℂ ((fun τ => jInvariant τ ^ 2) ∘ UpperHalfPlane.ofComplex)
        UpperHalfPlane.upperHalfPlaneSet := fun z hz => (jInvariant_analyticOnNhd z hz).pow 2
    exact han.meromorphicNFOn
  · intro γ _ τ
    dsimp only
    rw [jInvariant_SL2Z_invariant]
  · intro γ
    have hfun : (fun τ => jInvariant (γ • τ) ^ 2) = fun τ => jInvariant τ ^ 2 := by
      funext τ
      rw [jInvariant_SL2Z_invariant]
    rw [Nat.cast_one, hfun]
    exact jInvariant_sq_cusp_meromorphic

private lemma jInvariant_unbounded (M : ℝ) :
    ∃ τ : ℍ, M < ‖jInvariant τ‖ := by
  have hE4_an : AnalyticAt ℂ (UpperHalfPlane.cuspFunction (1 : ℝ) (ModularForm.E₄ : ℍ → ℂ)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₄ zero_lt_one
      one_mem_strictPeriods_SL
  have hE4_zero : UpperHalfPlane.cuspFunction (1 : ℝ) (ModularForm.E₄ : ℍ → ℂ) 0 = 1 := by
    have hc := EisensteinSeries.E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩
    simpa [UpperHalfPlane.qExpansion_coeff] using hc
  have hE4_tendsto : Tendsto (ModularForm.E₄ : ℍ → ℂ) atImInfty (𝓝 1) := by
    have hcomp : (UpperHalfPlane.cuspFunction (1 : ℝ) (ModularForm.E₄ : ℍ → ℂ) ∘
        fun τ : ℍ => Function.Periodic.qParam 1 τ) = (ModularForm.E₄ : ℍ → ℂ) := by
      funext τ
      exact SlashInvariantFormClass.eq_cuspFunction ModularForm.E₄ τ
        one_mem_strictPeriods_SL one_ne_zero
    rw [← hcomp, ← hE4_zero]
    exact hE4_an.continuousAt.tendsto.comp (UpperHalfPlane.qParam_tendsto_atImInfty zero_lt_one)
  have hE4_norm : Tendsto (fun τ : ℍ => ‖(ModularForm.E₄ τ) ^ 3‖) atImInfty (𝓝 1) := by
    have h1 := (hE4_tendsto.pow 3).norm
    simpa using h1
  have hE4_ev : ∀ᶠ τ in atImInfty, (1 / 2 : ℝ) < ‖(ModularForm.E₄ τ) ^ 3‖ :=
    hE4_norm.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  let ε : ℝ := 1 / (2 * (max M 0 + 1))
  have hε_pos : 0 < ε := by
    dsimp [ε]
    positivity
  have hΔ_norm : Tendsto (fun τ : ℍ => ‖ModularForm.discriminant τ‖) atImInfty (𝓝 0) := by
    simpa using ModularForm.discriminant_isZeroAtImInfty.norm
  have hΔ_ev : ∀ᶠ τ in atImInfty, ‖ModularForm.discriminant τ‖ < ε :=
    hΔ_norm.eventually (Iio_mem_nhds hε_pos)
  obtain ⟨τ, hE4τ, hΔτ⟩ := (hE4_ev.and hΔ_ev).exists
  refine ⟨τ, ?_⟩
  have hΔ_pos : 0 < ‖ModularForm.discriminant τ‖ :=
    norm_pos_iff.mpr (ModularForm.discriminant_ne_zero τ)
  have hM_le : M ≤ max M 0 := le_max_left M 0
  have hbound : max M 0 + 1 < ‖jInvariant τ‖ := by
    unfold jInvariant
    rw [norm_div, lt_div_iff₀ hΔ_pos]
    have h1 : (max M 0 + 1) * ‖ModularForm.discriminant τ‖ < (max M 0 + 1) * ε :=
      mul_lt_mul_of_pos_left hΔτ (by linarith [le_max_right M 0])
    have h2 : (max M 0 + 1) * ε = 1 / 2 := by
      dsimp [ε]
      have hpos : (max M 0 + 1 : ℝ) ≠ 0 := by linarith [le_max_right M 0]
      field_simp [hpos]
    linarith
  linarith

private lemma jInvariant_sq_nonconst :
    ∃ τ₁ τ₂ : ℍ, jInvariant τ₁ ^ 2 ≠ jInvariant τ₂ ^ 2 := by
  let τ₁ : ℍ := UpperHalfPlane.I
  obtain ⟨τ₂, hτ₂⟩ := jInvariant_unbounded ‖jInvariant τ₁‖
  refine ⟨τ₁, τ₂, fun h => ?_⟩
  have hn : ‖jInvariant τ₁‖ ^ 2 = ‖jInvariant τ₂‖ ^ 2 := by
    have := congr_arg norm h
    simpa [norm_pow] using this
  nlinarith [norm_nonneg (jInvariant τ₁)]

private lemma coeff_comp_X_sq_odd (P : Polynomial ℂ) (k : ℕ) :
    (P.comp (Polynomial.X ^ 2)).coeff (2 * k + 1) = 0 := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hne : 2 * k + 1 ≠ 2 * i := by omega
  simp [hne]

private lemma coeff_comp_X_sq_even (Q : Polynomial ℂ) (k : ℕ) :
    (Q.comp (Polynomial.X ^ 2)).coeff (2 * k) = Q.coeff k := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  by_cases hk : k ∈ Q.support
  · rw [Finset.sum_eq_single k]
    · rw [← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp
    · intro i _ hik
      rw [← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hne : 2 * k ≠ 2 * i := by omega
      simp [hne]
    · intro h
      exact (h hk).elim
  · rw [Polynomial.notMem_support_iff.mp hk]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hne : 2 * k ≠ 2 * i := by
      intro heq
      have hik : k = i := by omega
      exact hk (hik ▸ hi)
    simp [hne]

private lemma poly_eval_analyticOnNhd (R : Polynomial ℂ) :
    AnalyticOnNhd ℂ (fun z => R.eval (jInvariant (UpperHalfPlane.ofComplex z)))
      UpperHalfPlane.upperHalfPlaneSet := by
  intro z hz
  have hj : AnalyticAt ℂ (jInvariant ∘ UpperHalfPlane.ofComplex) z :=
    jInvariant_analyticOnNhd z hz
  have hfun : (fun w => R.eval (jInvariant (UpperHalfPlane.ofComplex w))) =
      fun w => ∑ i ∈ R.support, R.coeff i * (jInvariant (UpperHalfPlane.ofComplex w)) ^ i := by
    funext w
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  rw [hfun]
  exact Finset.analyticAt_fun_sum R.support fun i _ =>
    analyticAt_const.mul (hj.pow i)

private lemma not_isRationallyExpressible_jInvariant_sq :
    ¬ IsRationallyExpressible jInvariant (fun τ => jInvariant τ ^ 2) := by
  rintro ⟨P, Q, hQ, U, hU_open, ⟨z₀, hz₀⟩, hU_sub, hEq⟩
  let R : Polynomial ℂ := Q.comp (Polynomial.X ^ 2) * Polynomial.X - P.comp (Polynomial.X ^ 2)
  have hR_ne : R ≠ 0 := by
    intro hR0
    have hcoeff := congr_arg (fun F : Polynomial ℂ => F.coeff (2 * Q.natDegree + 1)) hR0
    simp only [R, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_zero,
      coeff_comp_X_sq_even, coeff_comp_X_sq_odd, sub_zero, Polynomial.coeff_natDegree] at hcoeff
    exact hQ (Polynomial.leadingCoeff_eq_zero.mp hcoeff)
  have hzero_on_U : ∀ z ∈ U, R.eval (jInvariant (UpperHalfPlane.ofComplex z)) = 0 := by
    intro z hz
    simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_comp,
      Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
    exact hEq z hz
  have hev : (fun z => R.eval (jInvariant (UpperHalfPlane.ofComplex z))) =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [hU_open.mem_nhds hz₀] with z hz
    exact hzero_on_U z hz
  have hzero_all : Set.EqOn (fun z => R.eval (jInvariant (UpperHalfPlane.ofComplex z))) 0
      UpperHalfPlane.upperHalfPlaneSet :=
    (poly_eval_analyticOnNhd R).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (Convex.isPreconnected (convex_halfSpace_im_gt 0)) (hU_sub hz₀) hev
  let M : ℝ := ∑ w ∈ R.roots.toFinset, ‖w‖
  obtain ⟨τ, hτ⟩ := jInvariant_unbounded M
  have hroot : R.eval (jInvariant τ) = 0 := by
    have h1 := hzero_all τ.2
    simpa [UpperHalfPlane.ofComplex_apply_of_im_pos τ.2] using h1
  have hmem : jInvariant τ ∈ R.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hR_ne, Polynomial.IsRoot.def]
    exact hroot
  have hle : ‖jInvariant τ‖ ≤ M :=
    Finset.single_le_sum (f := fun w : ℂ => ‖w‖) (fun _ _ => norm_nonneg _) hmem
  linarith

end OMA.S_mo_330131.DisproofAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_330131.main) := by
  intro hmain
  exact OMA.S_mo_330131.DisproofAux.not_isRationallyExpressible_jInvariant_sq
    (hmain 1 Nat.one_pos (fun τ => OMA.S_mo_330131.jInvariant τ ^ 2)
      OMA.S_mo_330131.DisproofAux.jInvariant_sq_isModularFunction
      OMA.S_mo_330131.DisproofAux.jInvariant_sq_nonconst)
