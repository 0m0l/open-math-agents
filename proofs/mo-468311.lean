import OMAStatements.S_mo_468311

theorem OMA.solution : type_of% @OMA.S_mo_468311.main := by
  intro k G _ _ H _ χ a
  dsimp only
  set ρ : MonoidAlgebra k G :=
    ∑ h : H, MonoidAlgebra.single (h : G) (1 : k) * χ * MonoidAlgebra.single ((h : G)⁻¹) (1 : k)
  have hconj :
      MonoidAlgebra.single (a : G) (1 : k) * ρ * MonoidAlgebra.single ((a : G)⁻¹) (1 : k) = ρ := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun h => ?_
    rw [Equiv.coe_mulLeft, Subgroup.coe_mul, mul_inv_rev]
    rw [← mul_assoc, ← mul_assoc, MonoidAlgebra.single_mul_single, one_mul]
    rw [mul_assoc, MonoidAlgebra.single_mul_single, one_mul]
  have hmul := congrArg (· * MonoidAlgebra.single (a : G) (1 : k)) hconj
  rw [mul_assoc, MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul] at hmul
  have hone : MonoidAlgebra.single (1 : G) (1 : k) = 1 := rfl
  rw [hone, mul_one] at hmul
  exact hmul
