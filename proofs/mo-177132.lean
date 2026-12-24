import OMAStatements.S_mo_177132

open LinearMap Module

theorem OMA.solution : type_of% @OMA.S_mo_177132.main := by
  intro V _ _ _
  constructor
  · rintro ⟨J, hJ⟩
    have hdet : LinearMap.det (J.comp J) = LinearMap.det (-LinearMap.id : V →ₗ[ℝ] V) :=
      congrArg LinearMap.det hJ
    have hneg_id : (-LinearMap.id : V →ₗ[ℝ] V) = (-1 : ℝ) • LinearMap.id := by
      rw [neg_one_smul]
    rw [hneg_id, LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, mul_one] at hdet
    have hsq : (0 : ℝ) ≤ (LinearMap.det J) ^ 2 := sq_nonneg _
    rw [sq, hdet] at hsq
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have hneg : (-1 : ℝ) ^ Module.finrank ℝ V = -1 := hodd.neg_one_pow
    linarith
  · rintro ⟨k, hk⟩
    have hcard : Fintype.card (Fin k ⊕ Fin k) = Module.finrank ℝ V := by
      rw [Fintype.card_sum, Fintype.card_fin, hk]
    let e : V ≃ₗ[ℝ] (Fin k ⊕ Fin k → ℝ) :=
      LinearEquiv.ofFinrankEq V (Fin k ⊕ Fin k → ℝ) (by
        rw [Module.finrank_pi_fintype]
        simp [Module.finrank_self, Fintype.card_sum, Fintype.card_fin, hk])
    let J0 : (Fin k ⊕ Fin k → ℝ) →ₗ[ℝ] (Fin k ⊕ Fin k → ℝ) :=
      { toFun := fun f x => match x with
          | Sum.inl i => -f (Sum.inr i)
          | Sum.inr i => f (Sum.inl i)
        map_add' := fun f g => by
          ext x
          cases x <;> simp [add_comm]
        map_smul' := fun c f => by
          ext x
          cases x <;> simp }
    refine ⟨e.symm.toLinearMap.comp (J0.comp e.toLinearMap), ?_⟩
    ext v
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply]
    have hJ0 : J0 (J0 (e v)) = -(e v) := by
      ext x
      cases x <;> simp [J0]
    have h1 : e.toLinearMap (e.symm.toLinearMap (J0 (e.toLinearMap v))) = J0 (e v) :=
      e.apply_symm_apply (J0 (e v))
    rw [h1, hJ0, map_neg]
    exact congrArg Neg.neg (e.symm_apply_apply v)
