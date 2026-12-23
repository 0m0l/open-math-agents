import OMAStatements.S_mo_337163

open UpperHalfPlane MatrixGroups OMA.S_mo_337163

noncomputable section

private def j (γ : SL(2, ℤ)) (τ : ℍ) : ℂ :=
  (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)

private def root (γ : SL(2, ℤ)) (τ : ℍ) : ℂ := j γ τ ^ (1 / 2 : ℂ)

private lemma j_ne_zero (γ : SL(2, ℤ)) (τ : ℍ) : j γ τ ≠ 0 := by
  simpa [j, denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix] using denom_ne_zero γ τ

private lemma half_pow_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  simpa only [one_div] using Complex.cpow_ofNat_inv_pow z 2

private lemma root_sq (γ : SL(2, ℤ)) (τ : ℍ) : root γ τ ^ 2 = j γ τ :=
  half_pow_sq _

private lemma root_ne_zero (γ : SL(2, ℤ)) (τ : ℍ) : root γ τ ≠ 0 := by
  intro h
  exact j_ne_zero γ τ (by rw [← root_sq, h, zero_pow (by decide : 2 ≠ 0)])

private lemma continuous_root (γ : SL(2, ℤ)) : Continuous (root γ) := by
  by_cases hc : γ 1 0 = 0
  · change Continuous (fun τ => j γ τ ^ (1 / 2 : ℂ))
    simpa [j, hc] using
      (continuous_const : Continuous fun _ : ℍ => (γ 1 1 : ℂ) ^ (1 / 2 : ℂ))
  · have hj : Continuous (j γ) := by unfold j; fun_prop
    refine continuous_iff_continuousAt.mpr fun τ => ?_
    have him : (j γ τ).im ≠ 0 := by
      simp [j, Complex.mul_im, hc, τ.im_ne_zero]
    exact (continuousAt_cpow_const (b := (1 / 2 : ℂ)) (Or.inr him)).comp
      hj.continuousAt

private def etaOn (τ : ℍ) : ℂ := ModularForm.eta (τ : ℂ)

private lemma etaOn_ne_zero (τ : ℍ) : etaOn τ ≠ 0 :=
  ModularForm.eta_ne_zero τ.2

private lemma continuous_etaOn : Continuous etaOn := by
  refine continuous_iff_continuousAt.mpr fun τ => ?_
  exact (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet τ.2).continuousAt.comp
    UpperHalfPlane.continuous_coe.continuousAt

private lemma etaOn_pow_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    etaOn (γ • τ) ^ 24 = j γ τ ^ 12 * etaOn τ ^ 24 := by
  have h := SlashInvariantForm.slash_action_generators_SL2Z
    ModularForm.discriminant_S_invariant ModularForm.discriminant_T_invariant γ
  have hτ := (ModularForm.slash_action_eq'_iff 12 ModularForm.discriminant γ τ).mp
    (congrFun h τ)
  simpa only [ModularForm.discriminant, etaOn, j, zpow_ofNat] using hτ

private def etaQuotient (γ : SL(2, ℤ)) (τ : ℍ) : ℂ :=
  etaOn (γ • τ) / (root γ τ * etaOn τ)

private lemma etaQuotient_pow (γ : SL(2, ℤ)) (τ : ℍ) : etaQuotient γ τ ^ 24 = 1 := by
  have hr : root γ τ ^ 24 = j γ τ ^ 12 := by
    change root γ τ ^ (2 * 12) = _
    rw [pow_mul, root_sq]
  rw [etaQuotient, div_pow, mul_pow, hr, etaOn_pow_smul, div_self (mul_ne_zero
    (pow_ne_zero _ (j_ne_zero γ τ)) (pow_ne_zero _ (etaOn_ne_zero τ)))]

private lemma etaQuotient_constant (γ : SL(2, ℤ)) (τ : ℍ) :
    etaQuotient γ τ = etaQuotient γ UpperHalfPlane.I := by
  have hcont : Continuous (etaQuotient γ) := by
    have hg : Continuous (fun z : ℍ => γ • z) :=
      continuous_const_smul (γ : GL (Fin 2) ℝ)
    exact (continuous_etaOn.comp hg).div ((continuous_root γ).mul continuous_etaOn)
      fun z => mul_ne_zero (root_ne_zero γ z) (etaOn_ne_zero z)
  have hconn : IsPreconnected (Set.range (etaQuotient γ)) := by
    simpa only [Set.image_univ] using isPreconnected_univ.image _ hcont.continuousOn
  have hfin : (Set.range (etaQuotient γ)).Finite :=
    (Polynomial.nthRootsFinset 24 (1 : ℂ)).finite_toSet.subset (by
      rintro _ ⟨z, rfl⟩
      exact (Polynomial.mem_nthRootsFinset (by decide : 0 < 24) 1).2 (etaQuotient_pow γ z))
  by_contra hne
  exact (hconn.infinite_of_nontrivial
    ⟨_, ⟨τ, rfl⟩, _, ⟨UpperHalfPlane.I, rfl⟩, hne⟩) hfin

private lemma etaQuotient_mul_root (γ : SL(2, ℤ)) (τ : ℍ) :
    etaQuotient γ UpperHalfPlane.I * root γ τ = etaOn (γ • τ) / etaOn τ := by
  rw [← etaQuotient_constant γ τ, etaQuotient]
  field_simp [root_ne_zero γ τ]

private lemma zpow_then_pow (z : ℂ) (m : ℤ) (n : ℕ) : (z ^ m) ^ n = (z ^ n) ^ m := by
  simpa only [zpow_natCast] using zpow_comm z m (n : ℤ)

private lemma slash_action_exists (m : ℤ) :
    ∃ v : SL(2, ℤ) → ℂ, (∀ γ, v γ ^ 24 = 1) ∧
      ∀ (f : ℍ → ℂ) (γ γ' : SL(2, ℤ)),
        hslash m v (hslash m v f γ) γ' = hslash m v f (γ * γ') := by
  let v : SL(2, ℤ) → ℂ := fun γ => etaQuotient γ UpperHalfPlane.I ^ (-m)
  refine ⟨v, ?_, ?_⟩
  · intro γ
    dsimp only [v]
    rw [zpow_then_pow, etaQuotient_pow, one_zpow]
  · have hslash_eq (f : ℍ → ℂ) (γ : SL(2, ℤ)) (τ : ℍ) :
        hslash m v f γ τ = (etaOn (γ • τ) / etaOn τ) ^ (-m) * f (γ • τ) := by
      change v γ * root γ τ ^ (-m) * f (γ • τ) = _
      dsimp only [v]
      rw [← mul_zpow, etaQuotient_mul_root]
    intro f γ γ'
    funext τ
    rw [hslash_eq, hslash_eq, hslash_eq, ← mul_assoc, ← mul_zpow,
      div_mul_div_cancel₀' (etaOn_ne_zero (γ' • τ)), mul_smul]

private lemma slash_action_no_sign (m : ℤ) (hm : Odd m) :
    ¬ ∃ v : SL(2, ℤ) → ℂ, (∀ γ, v γ = 1 ∨ v γ = -1) ∧
      ∀ (f : ℍ → ℂ) (γ γ' : SL(2, ℤ)),
        hslash m v (hslash m v f γ) γ' = hslash m v f (γ * γ') := by
  rintro ⟨v, hv, ha⟩
  have hsq (γ : SL(2, ℤ)) : v γ ^ 2 = 1 := by
    rcases hv γ with h | h <;> norm_num [h]
  have h1 (τ : ℍ) : root (1 : SL(2, ℤ)) τ = 1 := by
    simp [root, j, Matrix.SpecialLinearGroup.coe_one]
  have hn (τ : ℍ) : root (-1 : SL(2, ℤ)) τ = (-1 : ℂ) ^ (1 / 2 : ℂ) := by
    simp [root, j, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one]
  have hv1 := congrFun (ha (fun _ => 1) 1 1) UpperHalfPlane.I
  change v 1 * root 1 _ ^ (-m) * (v 1 * root 1 _ ^ (-m) * 1) =
    v (1 * 1) * root (1 * 1) _ ^ (-m) * 1 at hv1
  simp only [h1, one_zpow, mul_one] at hv1
  rw [← pow_two, hsq] at hv1
  have hneg := congrFun (ha (fun _ => 1) (-1) (-1)) UpperHalfPlane.I
  change v (-1) * root (-1) _ ^ (-m) * (v (-1) * root (-1) _ ^ (-m) * 1) =
    v ((-1) * (-1)) * root ((-1) * (-1)) _ ^ (-m) * 1 at hneg
  simp only [neg_mul_neg, hn, h1, one_zpow, mul_one] at hneg
  rw [← pow_two, mul_pow, hsq, one_mul, zpow_then_pow, half_pow_sq,
    hm.neg.neg_one_zpow] at hneg
  rw [← hv1] at hneg
  exact (by norm_num : (-1 : ℂ) ≠ 1) hneg

theorem OMA.solution : type_of% @OMA.S_mo_337163.main :=
  ⟨slash_action_exists, slash_action_no_sign⟩
