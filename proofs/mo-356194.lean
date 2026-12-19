import OMAStatements.S_mo_356194

-- Problem: Module structure for $\mathbb{Z}$
-- Upstream: formal-conjectures statements/mo-356194.lean:0 (declaration OMA.S_mo_356194.main)
-- Credit: @ACabrejas (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_356194.main := by
  intro R _
  constructor
  · rintro ⟨hM⟩
    letI := hM
    refine ⟨{
      toFun := fun r => r • (1 : ℤ)
      map_one' := one_smul R (1 : ℤ)
      map_zero' := zero_smul R (1 : ℤ)
      map_add' := fun r s => add_smul r s (1 : ℤ)
      map_mul' := fun r s => ?_
    }⟩
    rw [mul_smul]
    have hsmul : ∀ (a : R) (n : ℤ), a • n = (a • (1 : ℤ)) * n := by
      intro a n
      conv_lhs => rw [← mul_one n, ← smul_eq_mul n (1 : ℤ)]
      rw [smul_comm, smul_eq_mul, mul_comm]
    exact hsmul r (s • (1 : ℤ))
  · rintro ⟨f⟩
    exact ⟨Module.compHom ℤ f⟩

