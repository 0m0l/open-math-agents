import OMAStatements.S_mo_160141

open OMA.S_mo_160141

theorem OMA.solution : type_of% @OMA.S_mo_160141.main := by
  intro R L _ _ _
  constructor
  · intro c
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y z
      simp [rescaledBracket, add_lie, smul_add]
    · intro x y z
      simp [rescaledBracket, lie_add, smul_add]
    · intro r x y
      simp only [rescaledBracket, smul_lie]
      rw [smul_comm]
    · intro r x y
      simp only [rescaledBracket, lie_smul]
      rw [smul_comm]
    · intro x
      simp [rescaledBracket]
    · intro x y z
      simp only [rescaledBracket, lie_smul, ← smul_add]
      rw [lie_jacobi, smul_zero, smul_zero]
  · intro u
    refine ⟨{
      toFun := fun x => ((u⁻¹ : Rˣ) : R) • x
      invFun := fun x => (u : R) • x
      map_add' := fun x y => smul_add _ x y
      map_smul' := fun r x => by simp only [RingHom.id_apply]; rw [smul_comm]
      left_inv := fun x => by
        simp [smul_smul]
      right_inv := fun x => by
        simp [smul_smul]
    }, fun x y => ?_⟩
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, rescaledBracket,
      smul_lie, lie_smul, smul_smul]
    have hmul : (u : R) * (((u⁻¹ : Rˣ) : R) * ((u⁻¹ : Rˣ) : R)) = ((u⁻¹ : Rˣ) : R) := by
      rw [← mul_assoc, Units.mul_inv, one_mul]
    rw [hmul]
