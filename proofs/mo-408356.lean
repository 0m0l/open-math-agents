import OMAStatements.S_mo_408356

namespace OMA.P_mo_408356

open OMA.S_mo_408356
open Set Metric Filter Complex UpperHalfPlane Real Function ModularForm ModularGroup
open EisensteinSeries Derivative
open scoped Topology Manifold ModularForm MatrixGroups
open scoped UpperHalfPlane

noncomputable section

private def scale : ℂ := 2 * (Real.pi : ℂ) * Complex.I

private lemma scale_ne : scale ≠ 0 := by
  simp [scale, Real.pi_ne_zero, Complex.I_ne_zero]

private lemma qParam_deriv (z : ℂ) :
    HasDerivAt (Periodic.qParam 1) (scale * Periodic.qParam 1 z) z := by
  have he : Periodic.qParam 1 = fun w ↦ Complex.exp (scale * w) := by
    ext w
    simp [Periodic.qParam, scale]
  rw [he]
  exact (((hasDerivAt_id z).const_mul scale).cexp).congr_deriv (by simp [mul_comm])

private lemma cusp_limit {f : ℍ → ℂ} (hper : Periodic (f ∘ ofComplex) 1)
    (hhol : MDiff f) (hbd : IsBoundedAtImInfty f) :
    Tendsto f atImInfty (𝓝 (cuspFunction 1 f 0)) := by
  apply ((analyticAt_cuspFunction_zero one_pos hper hhol hbd).continuousAt.tendsto.comp
    (qParam_tendsto_atImInfty one_pos)).congr
  intro z
  exact eq_cuspFunction z one_ne_zero hper

private lemma normalized_deriv_limit {f : ℍ → ℂ} (hper : Periodic (f ∘ ofComplex) 1)
    (hhol : MDiff f) (hbd : IsBoundedAtImInfty f) :
    Tendsto (normalizedDerivOfComplex f) atImInfty (𝓝 0) := by
  have hc := (analyticAt_cuspFunction_zero one_pos hper hhol hbd).deriv.continuousAt
  have ht := (hc.tendsto.comp (qParam_tendsto_atImInfty one_pos)).mul
    (qParam_tendsto_atImInfty one_pos)
  rw [mul_zero] at ht
  refine ht.congr fun z ↦ ?_
  have hq : ‖Periodic.qParam 1 (z : ℂ)‖ < 1 := by
    simpa using (Periodic.norm_qParam_lt_iff zero_lt_one 0 (z : ℂ)).mpr z.im_pos
  have hd := (differentiableAt_cuspFunction one_pos hper hhol hbd hq).hasDerivAt.comp
    (z : ℂ) (qParam_deriv z)
  have he : (f ∘ ofComplex) =ᶠ[𝓝 (z : ℂ)] cuspFunction 1 f ∘ Periodic.qParam 1 := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simpa [Function.comp_apply, ofComplex_apply_of_im_pos hw] using
      (eq_cuspFunction (⟨w, hw⟩ : ℍ) one_ne_zero hper).symm
  rw [normalizedDerivOfComplex, (hd.congr_of_eventuallyEq he).deriv]
  change _ = scale⁻¹ * (_ * (scale * _))
  field_simp [scale_ne]
  exact mul_comm _ _

private lemma E2_periodic : Periodic (E2 ∘ ofComplex) 1 := by
  intro z
  change E2 (ofComplex (z + (1 : ℂ))) = E2 (ofComplex z)
  by_cases hz : 0 < z.im
  · let w : ℍ := ⟨z, hz⟩
    have h := congrFun (E2_slash_action ModularGroup.T) w
    have hden : denom ModularGroup.T w = 1 := by
      have h10 : ModularGroup.T 1 0 = (0 : ℤ) := rfl
      have h11 : ModularGroup.T 1 1 = (1 : ℤ) := rfl
      rw [ModularGroup.denom_apply, h10, h11]
      simp
    rw [ModularForm.SL_slash_apply, hden, one_zpow, mul_one,
      modular_T_smul] at h
    simp only [EisensteinSeries.D2_T, smul_zero, sub_zero] at h
    have he : ofComplex (z + (1 : ℂ)) = (1 : ℝ) +ᵥ w := by
      have hz' : 0 < (z + (1 : ℂ)).im := by simpa using hz
      rw [ofComplex_apply_of_im_pos hz']
      apply UpperHalfPlane.ext
      simp [w, add_comm]
    simpa [he, ofComplex_apply_of_im_pos hz, w] using h
  · have hz' : (z + (1 : ℂ)).im ≤ 0 := by simpa using le_of_not_gt hz
    rw [ofComplex_apply_of_im_nonpos hz', ofComplex_apply_of_im_nonpos (le_of_not_gt hz)]

set_option maxHeartbeats 2000000 in
private lemma E2_limit : Tendsto E2 atImInfty (𝓝 1) := by
  have hc := analyticAt_cuspFunction_zero one_pos E2_periodic
    E2_mdifferentiable isBoundedAtImInfty_E2
  have hs (z : ℍ) : HasSum
      (fun m : ℕ ↦ (if m = 0 then (1 : ℂ) else -24 * (ArithmeticFunction.sigma 1 m : ℂ)) •
        Periodic.qParam 1 z ^ m) (E2 z) := by
    simpa only [Periodic.qParam, ofReal_one, div_one] using hasSum_qExpansion_E2 (z := z)
  have hp := hasFPowerSeriesOnBall_cuspFunction one_pos hc hs
  have he : cuspFunction 1 E2 0 = 1 := by
    simpa using (hp.coeff_zero (fun _ ↦ (0 : ℂ))).symm
  simpa only [he] using cusp_limit E2_periodic E2_mdifferentiable isBoundedAtImInfty_E2

private lemma modular_limit {k : ℤ} (F : ModularForm 𝒮ℒ k) :
    Tendsto F atImInfty (𝓝 ((qExpansion 1 F).coeff 0)) := by
  rw [qExpansion_coeff]
  simpa using cusp_limit (SlashInvariantFormClass.periodic_comp_ofComplex F one_mem_strictPeriods_SL)
    (ModularFormClass.holo F) (ModularFormClass.bdd_at_infty F)

private lemma E4_limit : Tendsto E₄ atImInfty (𝓝 1) := by
  simpa [E₄, E_qExpansion_coeff_zero (by norm_num : (3 : ℕ) ≤ 4) (show Even (4 : ℕ) from ⟨2, rfl⟩)]
    using modular_limit E₄

private lemma E6_limit : Tendsto E₆ atImInfty (𝓝 1) := by
  simpa [E₆, E_qExpansion_coeff_zero (by norm_num : (3 : ℕ) ≤ 6) (show Even (6 : ℕ) from ⟨3, rfl⟩)]
    using modular_limit E₆

private lemma modular_deriv_limit {k : ℤ} (F : ModularForm 𝒮ℒ k) :
    Tendsto (normalizedDerivOfComplex F) atImInfty (𝓝 0) :=
  normalized_deriv_limit (SlashInvariantFormClass.periodic_comp_ofComplex F one_mem_strictPeriods_SL)
    (ModularFormClass.holo F) (ModularFormClass.bdd_at_infty F)

private lemma slash_eq_self {k : ℤ} (F : ModularForm 𝒮ℒ k) (γ : SL(2, ℤ)) :
    (F : ℍ → ℂ) ∣[k] γ = F :=
  F.slash_action_eq' _ ⟨γ, rfl⟩

-- The differences in the Ramanujan identities are cusp forms of weight below twelve.
private lemma cusp_vanish {k : ℤ} (hk : k < 12) {F : ℍ → ℂ}
    (hhol : MDiff F) (hinv : ∀ γ : SL(2, ℤ), F ∣[k] γ = F)
    (hzero : Tendsto F atImInfty (𝓝 0)) : F = 0 := by
  let G : CuspForm 𝒮ℒ k :=
    { toFun := F
      slash_action_eq' := by rintro _ ⟨γ, rfl⟩; exact hinv γ
      holo' := hhol
      zero_at_cusps' := by
        intro c hc
        obtain ⟨γ, rfl⟩ := isCusp_SL2Z_iff'.mp hc
        rw [OnePoint.IsZeroAt.smul_iff]
        change OnePoint.IsZeroAt OnePoint.infty (F ∣[k] γ) k
        rw [hinv, OnePoint.isZeroAt_infty_iff]
        exact hzero }
  have h := CuspForm.rank_eq_zero_of_weight_lt_twelve hk
  have hG : G = 0 := by
    obtain ⟨a, ha, hG⟩ := (rank_eq_zero_iff.mp h) G
    exact (smul_eq_zero.mp hG).resolve_left ha
  exact congrArg (fun g : CuspForm 𝒮ℒ k ↦ (g : ℍ → ℂ)) hG

private lemma serre_limit {k : ℤ} (F : ModularForm 𝒮ℒ k)
    (hF : Tendsto F atImInfty (𝓝 1)) :
    Tendsto (serreDerivative (k : ℂ) F) atImInfty (𝓝 (-(k : ℂ) / 12)) := by
  simpa [serreDerivative, div_eq_mul_inv] using
    (modular_deriv_limit F).sub (((tendsto_const_nhds (x := (k : ℂ) * 12⁻¹)).mul E2_limit).mul hF)

private lemma ramanujan_four :
    normalizedDerivOfComplex E₄ = fun z ↦ (E2 z * E₄ z - E₆ z) / 3 := by
  let F : ℍ → ℂ := serreDerivative 4 E₄ + (1 / 3 : ℂ) • (E₆ : ℍ → ℂ)
  have he : F = 0 := by
    refine cusp_vanish (k := 6) (by norm_num) ?_ (fun γ ↦ ?_) ?_
    · exact (serreDerivative_mdifferentiable 4 (ModularFormClass.holo E₄)).add
        ((ModularFormClass.holo E₆).const_smul _)
    · simp only [F, SlashAction.add_slash, SL_smul_slash, slash_eq_self]
      exact congrArg (fun f : ℍ → ℂ ↦ f + (1 / 3 : ℂ) • (E₆ : ℍ → ℂ))
        (serreDerivative_slash_invariant (ModularFormClass.holo E₄) (slash_eq_self E₄ γ))
    · have ht := (serre_limit E₄ E4_limit).add (E6_limit.const_smul (1 / 3 : ℂ))
      rw [show (-((4 : ℤ) : ℂ) / 12) + (1 / 3 : ℂ) • (1 : ℂ) = 0 by norm_num [smul_eq_mul]] at ht
      exact ht
  ext z
  have hz := congrFun he z
  simp only [F, serreDerivative_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply] at hz
  linear_combination hz

private lemma ramanujan_six :
    normalizedDerivOfComplex E₆ = fun z ↦ (E2 z * E₆ z - E₄ z ^ 2) / 2 := by
  let E8 : ModularForm 𝒮ℒ 8 := E₄.mul E₄
  let F : ℍ → ℂ := serreDerivative 6 E₆ + (1 / 2 : ℂ) • (E8 : ℍ → ℂ)
  have he : F = 0 := by
    refine cusp_vanish (k := 8) (by norm_num) ?_ (fun γ ↦ ?_) ?_
    · exact (serreDerivative_mdifferentiable 6 (ModularFormClass.holo E₆)).add
        ((ModularFormClass.holo E8).const_smul _)
    · simp only [F, SlashAction.add_slash, SL_smul_slash, slash_eq_self]
      exact congrArg (fun f : ℍ → ℂ ↦ f + (1 / 2 : ℂ) • (E8 : ℍ → ℂ))
        (serreDerivative_slash_invariant (ModularFormClass.holo E₆) (slash_eq_self E₆ γ))
    · have h8 : Tendsto E8 atImInfty (𝓝 1) := by
        change Tendsto (fun z ↦ E₄ z * E₄ z) atImInfty (𝓝 1)
        simpa only [one_mul] using E4_limit.mul E4_limit
      have ht := (serre_limit E₆ E6_limit).add (h8.const_smul (1 / 2 : ℂ))
      rw [show (-((6 : ℤ) : ℂ) / 12) + (1 / 2 : ℂ) • (1 : ℂ) = 0 by norm_num [smul_eq_mul]] at ht
      exact ht
  ext z
  have hz := congrFun he z
  simp only [F, serreDerivative_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply] at hz
  rw [show E8 z = E₄ z * E₄ z from rfl] at hz
  linear_combination hz

private def ratio (γ : SL(2, ℤ)) (z : ℍ) : ℂ := γ 1 0 / denom γ z

private lemma ratio_deriv (γ : SL(2, ℤ)) (z : ℍ) :
    HasDerivAt (ratio γ ∘ ofComplex) (-(ratio γ z)^2) z := by
  let g := (γ : GL (Fin 2) ℝ)
  have hd := (hasDerivAt_denom_zpow g (-1) z).const_mul (g 1 0 : ℂ)
  have he : (ratio γ ∘ ofComplex) =ᶠ[𝓝 (z : ℂ)]
      fun w ↦ (g 1 0 : ℂ) * denom g w ^ (-1 : ℤ) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simp [Function.comp_apply, ratio, ofComplex_apply_of_im_pos hw, g, div_eq_mul_inv]
  refine (hd.congr_of_eventuallyEq he).congr_deriv ?_
  simp [ratio, g, zpow_neg, sq]
  ring

private lemma E2_slash_formula (γ : SL(2, ℤ)) :
    E2 ∣[(2 : ℤ)] γ = E2 + (12 * scale⁻¹) • ratio γ := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hs : (1 / (2 * riemannZeta 2)) * scale = - (12 * scale⁻¹) := by
    rw [show -(12 * scale⁻¹) = -12 * scale⁻¹ by ring]
    apply (eq_mul_inv_iff_mul_eq₀ scale_ne).2
    rw [mul_assoc, ← pow_two, show scale ^ 2 = -4 * (Real.pi : ℂ)^2 by
      simp only [scale, mul_pow, Complex.I_sq]
      ring, riemannZeta_two]
    field_simp [hp]
    ring
  ext z
  have hD : D2 γ z = scale * ratio γ z := by
    simp only [D2, scale, ratio, div_eq_mul_inv, mul_assoc]
  rw [E2_slash_action]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hD, ← mul_assoc, hs]
  ring

private lemma E2_correction_invariant (γ : SL(2, ℤ)) :
    (normalizedDerivOfComplex E2 - (1 / 12 : ℂ) • (E2 * E2)) ∣[(4 : ℤ)] γ =
      normalizedDerivOfComplex E2 - (1 / 12 : ℂ) • (E2 * E2) := by
  have hr : MDiff (ratio γ) := fun z ↦
    mdifferentiableAt_iff.mpr (ratio_deriv γ z).differentiableAt
  ext z
  have hD : normalizedDerivOfComplex (E2 ∣[(2 : ℤ)] γ) z =
      normalizedDerivOfComplex E2 z - (12 * scale⁻¹) * (scale⁻¹ * (ratio γ z)^2) := by
    rw [E2_slash_formula, normalizedDerivOfComplex_add _ _ E2_mdifferentiable (hr.const_smul _),
      normalizedDerivOfComplex_smul _ _ hr]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [show normalizedDerivOfComplex (ratio γ) z = scale⁻¹ * (-(ratio γ z)^2) by
      simp only [normalizedDerivOfComplex, (ratio_deriv γ z).deriv, scale]]
    ring
  have hd : normalizedDerivOfComplex (E2 ∣[(2 : ℤ)] γ) z =
      (normalizedDerivOfComplex E2 ∣[(4 : ℤ)] γ) z -
        2 * scale⁻¹ * ratio γ z * (E2 ∣[(2 : ℤ)] γ) z := by
    simpa [scale, ratio, mul_assoc] using
      congrFun (normalizedDerivOfComplex_SL_slash (γ := γ) (k := 2) E2_mdifferentiable) z
  have hm : ((E2 * E2) ∣[(4 : ℤ)] γ) z = ((E2 ∣[(2 : ℤ)] γ) z)^2 := by
    simpa [pow_two, Pi.mul_apply] using congrFun (ModularForm.mul_slash_SL2 2 2 γ E2 E2) z
  rw [hD, E2_slash_formula] at hd
  rw [E2_slash_formula] at hm
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hd hm
  rw [sub_eq_add_neg, SlashAction.add_slash, SlashAction.neg_slash, SL_smul_slash]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.neg_apply]
  rw [hm]
  linear_combination -hd

private lemma ramanujan_two :
    normalizedDerivOfComplex E2 = fun z ↦ (E2 z ^ 2 - E₄ z) / 12 := by
  let F : ℍ → ℂ :=
    (normalizedDerivOfComplex E2 - (1 / 12 : ℂ) • (E2 * E2)) + (1 / 12 : ℂ) • (E₄ : ℍ → ℂ)
  have he : F = 0 := by
    refine cusp_vanish (k := 4) (by norm_num) ?_ (fun γ ↦ ?_) ?_
    · exact ((normalizedDerivOfComplex_mdifferentiable E2_mdifferentiable).sub
        ((E2_mdifferentiable.mul E2_mdifferentiable).const_smul _)).add
        ((ModularFormClass.holo E₄).const_smul _)
    · simp only [F, SlashAction.add_slash, SL_smul_slash, slash_eq_self, E2_correction_invariant]
    · have ht := ((normalized_deriv_limit E2_periodic E2_mdifferentiable
        isBoundedAtImInfty_E2).sub ((E2_limit.mul E2_limit).const_smul (1 / 12 : ℂ))).add
        (E4_limit.const_smul (1 / 12 : ℂ))
      rw [show (0 : ℂ) - (1 / 12 : ℂ) • (1 * 1 : ℂ) + (1 / 12 : ℂ) • (1 : ℂ) = 0 by
        norm_num [smul_eq_mul]] at ht
      exact ht
  ext z
  have hz := congrFun he z
  simp only [F, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply,
    Pi.zero_apply] at hz
  linear_combination hz

private def vertical (t : ℝ) : ℍ :=
  ⟨Complex.I * (↑(max t 1) : ℂ), by simp⟩

private lemma vertical_limit : Tendsto vertical atTop atImInfty := by
  apply tendsto_comap_iff.mpr
  refine tendsto_id.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  simp [vertical, max_eq_left ht]

private lemma cusp_matrix (q : ℚ) :
    ∃ γ : SL(2, ℤ), let g := (γ : GL (Fin 2) ℝ)
      g 1 0 ≠ 0 ∧ g 0 0 / g 1 0 = (q : ℝ) := by
  have hc : IsCusp ((q : ℝ) : OnePoint ℝ) 𝒮ℒ :=
    isCusp_SL2Z_iff.mpr ⟨(q : OnePoint ℚ), by simp⟩
  obtain ⟨γ, hγ⟩ := isCusp_SL2Z_iff'.mp hc
  refine ⟨γ, ?_⟩
  change ((q : ℝ) : OnePoint ℝ) = (γ : GL (Fin 2) ℝ) • (OnePoint.infty : OnePoint ℝ) at hγ
  rw [OnePoint.smul_infty_eq_ite] at hγ
  split at hγ
  · simp at hγ
  · exact ⟨by assumption, (OnePoint.coe_injective hγ).symm⟩

private lemma denom_inverse_limit (g : GL (Fin 2) ℝ) (hg : g 1 0 ≠ 0) :
    Tendsto (fun t ↦ (denom g (vertical t))⁻¹) atTop (𝓝 0) := by
  have hlow : Tendsto (fun t : ℝ ↦ |g 1 0| * t) atTop atTop :=
    tendsto_id.const_mul_atTop (abs_pos.mpr hg)
  have hnorm : Tendsto (fun t ↦ ‖denom g (vertical t)‖) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ hlow
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have him := Complex.abs_im_le_norm (denom g (vertical t))
    simpa [denom, vertical, Complex.mul_im, max_eq_left ht, abs_mul,
      abs_of_nonneg (zero_le_one.trans ht)] using him
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [norm_inv]
  exact tendsto_inv_atTop_zero.comp hnorm

private lemma moebius_limit (γ : SL(2, ℤ)) (q : ℚ)
    (hc : (γ : GL (Fin 2) ℝ) 1 0 ≠ 0)
    (hq : (γ : GL (Fin 2) ℝ) 0 0 / (γ : GL (Fin 2) ℝ) 1 0 = (q : ℝ)) :
    Tendsto (fun t ↦ (↑(γ • vertical t) : ℂ)) atTop (𝓝 (q : ℂ)) := by
  let g := (γ : GL (Fin 2) ℝ)
  have hd : g.det.val = 1 := by simp [g]
  have hdet : (g 0 0 : ℂ) * g 1 1 - (g 0 1 : ℂ) * g 1 0 = 1 := by
    exact_mod_cast (Matrix.det_fin_two g.val ▸ (Matrix.GeneralLinearGroup.val_det_apply g).symm.trans hd)
  have hc' : (g 1 0 : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc
  have hq' : (g 0 0 : ℂ) / g 1 0 = (q : ℂ) := by exact_mod_cast hq
  have ht : Tendsto (fun t ↦ (q : ℂ) - (g 1 0 : ℂ)⁻¹ * (denom g (vertical t))⁻¹)
      atTop (𝓝 (q : ℂ)) := by
    simpa using tendsto_const_nhds.sub ((denom_inverse_limit g hc).const_mul (g 1 0 : ℂ)⁻¹)
  refine ht.congr fun t ↦ ?_
  rw [← hq', show (γ • vertical t) = g • vertical t by rfl,
    UpperHalfPlane.coe_smul_of_det_pos (by simp [hd])]
  have hden := denom_ne_zero g (vertical t)
  field_simp [hc', hden]
  simp only [num, denom]
  linear_combination hdet

-- At each rational cusp the weight-four transformation forces unbounded growth.
private lemma no_extension_at_cusp (q : ℚ) {V : Set ℂ} (hv : IsOpen V)
    (hq : (q : ℂ) ∈ V) {G : ℂ → ℂ} (hG : ContinuousOn G V)
    (he : EqOn (E₄ ∘ ofComplex) G (upperHalfPlaneSet ∩ V)) : False := by
  obtain ⟨γ, hc, hratio⟩ := cusp_matrix q
  have ht := moebius_limit γ q hc hratio
  have hg : Tendsto (fun t ↦ G ((γ • vertical t : ℍ) : ℂ)) atTop (𝓝 (G q)) := by
    exact (hG _ hq).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨ht, ht.eventually (hv.mem_nhds hq)⟩)
  let d : ℝ → ℂ := fun t ↦ denom γ (vertical t)
  have hzero : Tendsto (fun t ↦ G ((γ • vertical t : ℍ) : ℂ) * (d t)⁻¹ ^ 4) atTop (𝓝 0) := by
    simpa using hg.mul ((denom_inverse_limit _ hc).pow 4)
  have hone : Tendsto (fun t ↦ G ((γ • vertical t : ℍ) : ℂ) * (d t)⁻¹ ^ 4) atTop (𝓝 1) := by
    refine (E4_limit.comp vertical_limit).congr' ?_
    filter_upwards [ht.eventually (hv.mem_nhds hq)] with t htV
    have hh := congrFun (slash_eq_self E₄ γ) (vertical t)
    rw [ModularForm.SL_slash_apply] at hh
    have hEq := he (x := (↑(γ • vertical t) : ℂ)) ⟨(γ • vertical t).im_pos, htV⟩
    simp only [Function.comp_apply, ofComplex_apply] at hEq
    rw [hEq] at hh
    change E₄ (vertical t) = _
    rw [zpow_neg] at hh
    change G ((γ • vertical t : ℍ) : ℂ) * (d t ^ (4 : ℕ))⁻¹ = E₄ (vertical t) at hh
    rw [inv_pow]
    exact hh.symm
  exact zero_ne_one (tendsto_nhds_unique hzero hone)

private lemma disk_crosses_real {c z w : ℂ} {r : ℝ}
    (hz : z ∈ ball c r) (hw : w ∈ ball c r) (hz' : 0 < z.im) (hw' : w.im ≤ 0) :
    ∃ q : ℚ, (q : ℂ) ∈ ball c r := by
  have h := (convex_ball c r).isPreconnected.intermediate_value hw hz
    Complex.continuous_im.continuousOn
  obtain ⟨x, hx, hxi⟩ := h (show (0 : ℝ) ∈ Icc w.im z.im from ⟨hw', hz'.le⟩)
  have hx' : (x.re : ℂ) = x := Complex.ext rfl (by simpa using hxi.symm)
  have hmem : x.re ∈ Complex.ofReal ⁻¹' ball c r := by simpa [hx'] using hx
  have hd : DenseRange (fun q : ℚ ↦ (q : ℝ)) := Rat.denseRange_cast
  obtain ⟨_, ⟨ha, q, rfl⟩⟩ := hd.inter_open_nonempty _
    (isOpen_ball.preimage Complex.continuous_ofReal) ⟨x.re, hmem⟩
  exact ⟨q, by simpa using ha⟩

private def P : Field :=
  let x : Fin 3 → MvPolynomial (Fin 3) ℚ := MvPolynomial.X
  ![MvPolynomial.C (1 / 12) * (x 0 ^ 2 - x 1),
    MvPolynomial.C (1 / 3) * (x 0 * x 1 - x 2),
    MvPolynomial.C (1 / 2) * (x 0 * x 2 - x 1 ^ 2)]

-- The weights of the powers of scale absorb the factors in the normalized derivative.
private def graph (z : ℂ) : Fin 3 → ℂ :=
  ![scale * E2 (ofComplex z), scale ^ 2 * E₄ (ofComplex z),
    scale ^ 3 * E₆ (ofComplex z)]

private lemma graph_solves : Solves P upperHalfPlaneSet graph := by
  intro z hz i
  let τ : ℍ := ⟨z, hz⟩
  have hd (F : ℍ → ℂ) (hF : MDiff F) :
      HasDerivAt (F ∘ ofComplex) (scale * normalizedDerivOfComplex F τ) z := by
    have he := (mdifferentiableAt_iff.mp (hF τ)).hasDerivAt
    rw [show scale * normalizedDerivOfComplex F τ = deriv (F ∘ ofComplex) z by
      change scale * (scale⁻¹ * _) = _
      rw [← mul_assoc, mul_inv_cancel₀ scale_ne, one_mul]]
    exact he
  fin_cases i
  · have he := (hd E2 E2_mdifferentiable).const_mul scale
    rw [ramanujan_two] at he
    refine he.congr_deriv ?_
    simp [velocity, P, graph, τ, ofComplex_apply_of_im_pos (show 0 < z.im from hz)]
    ring
  · have he := (hd E₄ (ModularFormClass.holo E₄)).const_mul (scale ^ 2)
    rw [ramanujan_four] at he
    refine he.congr_deriv ?_
    simp [velocity, P, graph, τ, ofComplex_apply_of_im_pos (show 0 < z.im from hz)]
    ring
  · have he := (hd E₆ (ModularFormClass.holo E₆)).const_mul (scale ^ 3)
    rw [ramanujan_six] at he
    refine he.congr_deriv ?_
    simp [velocity, P, graph, τ, ofComplex_apply_of_im_pos (show 0 < z.im from hz)]
    ring

private lemma graph_leaf : IsGraphLeaf P upperHalfPlaneSet graph := by
  refine ⟨isOpen_upperHalfPlaneSet,
    ⟨⟨Complex.I, by simp [upperHalfPlaneSet]⟩, (convex_halfSpace_im_gt 0).isPreconnected⟩,
    graph_solves, ?_⟩
  rintro c r g hg ⟨z, hz, hagree⟩
  have he (i : Fin 3) : EqOn (fun t ↦ graph t i) (fun t ↦ g t i)
      (upperHalfPlaneSet ∩ ball c r) := by
    have hOpen := isOpen_upperHalfPlaneSet.inter (isOpen_ball (x := c) (ε := r))
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (DifferentiableOn.analyticOnNhd (fun _ ht ↦ (graph_solves _ ht.1 i).differentiableAt.differentiableWithinAt) hOpen)
      (DifferentiableOn.analyticOnNhd (fun _ ht ↦ (hg _ ht.2 i).differentiableAt.differentiableWithinAt) hOpen)
      (((convex_halfSpace_im_gt 0).inter (convex_ball c r)).isPreconnected) hz
      (hagree.mono fun _ h ↦ congrFun h i)
  have hsub : ball c r ⊆ upperHalfPlaneSet := by
    intro w hw
    by_contra hneg
    obtain ⟨q, hq⟩ := disk_crosses_real hz.2 hw hz.1 (le_of_not_gt hneg)
    apply no_extension_at_cusp q isOpen_ball hq (G := fun t ↦ (scale ^ 2)⁻¹ * g t 1)
    · exact (continuousOn_const.mul (fun t ht ↦ (hg t ht 1).continuousAt.continuousWithinAt))
    · intro t ht
      have h : scale ^ 2 * E₄ (ofComplex t) = g t 1 := he 1 ht
      change E₄ (ofComplex t) = (scale ^ 2)⁻¹ * g t 1
      rw [← h, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 scale_ne), one_mul]
  exact ⟨hsub, fun w hw ↦ funext fun i ↦ he i ⟨hsub hw, hw⟩⟩

private lemma im_subharmonic : Subharmonic upperHalfPlaneSet (fun z : ℂ ↦ -z.im) := by
  refine ⟨Complex.continuous_im.neg.continuousOn.upperSemicontinuousOn, ?_⟩
  intro z r hr _
  have h : InnerProductSpace.HarmonicOnNhd (fun w : ℂ ↦ -w.im) (closedBall z |r|) := by
    intro w _
    exact (analyticAt_id (𝕜 := ℂ) (z := w)).harmonicAt_im.neg
  exact (h.circleAverage_eq).ge

lemma witness : ¬ (∀ (P : Field) (U : Set ℂ) (f : ℂ → Fin 3 → ℂ), IsGraphLeaf P U f →
    ∀ u : ℂ → ℝ, Subharmonic U u → BddAbove (u '' U) → ∃ a : ℝ, ∀ z ∈ U, u z = a) := by
  intro h
  obtain ⟨a, ha⟩ := h P upperHalfPlaneSet graph graph_leaf (fun z ↦ -z.im)
    im_subharmonic ⟨0, by rintro _ ⟨z, hz, rfl⟩; exact neg_nonpos.mpr hz.le⟩
  have h1 := ha Complex.I (by simp [upperHalfPlaneSet])
  have h2 := ha (2 * Complex.I) (by norm_num [upperHalfPlaneSet, Complex.mul_im])
  norm_num [Complex.mul_im] at h1 h2
  linarith

end
end OMA.P_mo_408356

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408356.main) :=
  OMA.P_mo_408356.witness
