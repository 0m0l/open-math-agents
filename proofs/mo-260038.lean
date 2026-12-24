import OMAStatements.S_mo_260038
open IsLocalRing

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260038.main) := by
  intro h
  let K := Localization.AtPrime (⊥ : Ideal ℚ)
  have : IsFractionRing ℚ K := by simpa [Ideal.primeCompl_bot] using Localization.isLocalization (M := (⊥ : Ideal ℚ).primeCompl)
  have k : IsField K := (IsFractionRing.toField ℚ : Field K).toIsField
  have : IsAdicComplete (maximalIdeal K) K := by rw [isField_iff_maximalIdeal_eq.1 k]; infer_instance
  have c := (AdicCompletion.ofAlgEquiv (maximalIdeal K)).symm.toMulEquiv.isField k
  have := c.isDomain
  obtain ⟨-, i, j, -⟩ := h ℚ ⊥
  have z x : i x = 0 := by
    obtain ⟨y, e⟩ := Submodule.Quotient.mk_surjective _ (i x)
    obtain ⟨c, rfl⟩ := (IsFractionRing.surjective_iff_isField (K := FractionRing _)).2 c y
    exact e ▸ (Submodule.Quotient.mk_eq_zero _).2 ⟨c, rfl⟩
  exact one_ne_zero (j ((z 1).trans (z 0).symm))
