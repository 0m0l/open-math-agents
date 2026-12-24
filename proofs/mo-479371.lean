import OMAStatements.S_mo_479371

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_479371.main := by
  intro R P _ _ _ I
  have vanish (a : P) (ha : a ∈ I) (m : KaehlerDifferential R P) :
      (a • m) ⊗ₜ[P] (1 : P ⧸ I) = 0 := by
    have h : a • (1 : P ⧸ I) = 0 := by
      change Ideal.Quotient.mk I a * 1 = 0
      rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
      exact ha
    rw [TensorProduct.smul_tmul, h, TensorProduct.tmul_zero]
  constructor
  · intro x hx
    rw [pow_two] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [Derivation.leibniz, TensorProduct.add_tmul, vanish a ha, vanish b hb, zero_add]
    · intro a b ha hb
      rw [map_add, TensorProduct.add_tmul, ha, hb, zero_add]
  · intro p a ha
    rw [Derivation.leibniz, TensorProduct.add_tmul, vanish a ha, add_zero,
      TensorProduct.smul_tmul']
