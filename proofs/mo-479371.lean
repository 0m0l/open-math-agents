import OMAStatements.S_mo_479371

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_479371.main := by
  intro R P _ _ _ I
  have hsmul_zero : ∀ (a : P) (ω : KaehlerDifferential R P), a ∈ I →
      (a • ω) ⊗ₜ[P] (1 : P ⧸ I) = 0 := by
    intro a ω ha
    rw [TensorProduct.smul_tmul]
    have h0 : a • (1 : P ⧸ I) = 0 := by
      change Ideal.Quotient.mk I a * (1 : P ⧸ I) = 0
      rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
      exact ha
    rw [h0, TensorProduct.tmul_zero]
  constructor
  · intro x hx
    rw [sq] at hx
    refine Submodule.mul_induction_on (C := fun y =>
        KaehlerDifferential.D R P y ⊗ₜ[P] (1 : P ⧸ I) = 0) hx ?_ ?_
    · intro a ha b hb
      rw [Derivation.leibniz, TensorProduct.add_tmul, hsmul_zero a _ ha, hsmul_zero b _ hb, add_zero]
    · intro y z hy hz
      rw [map_add, TensorProduct.add_tmul, hy, hz, add_zero]
  · intro p a ha
    rw [Derivation.leibniz, TensorProduct.add_tmul, hsmul_zero a _ ha, add_zero,
      TensorProduct.smul_tmul']
