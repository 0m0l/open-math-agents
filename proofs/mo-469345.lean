import OMAStatements.S_mo_469345

theorem OMA.solution : type_of% @OMA.S_mo_469345.main := by
  intro G _ H
  refine ⟨{
    toFun := fun p => (p.1, p.1⁻¹ * p.2)
    invFun := fun p => (p.1, p.1 * p.2)
    left_inv := fun ⟨g, g'⟩ => by
      simp [mul_inv_cancel_left]
    right_inv := fun ⟨g, u⟩ => by
      simp [inv_mul_cancel_left]
    map_mul' := fun ⟨g₁, g₁'⟩ ⟨g₂, g₂'⟩ => by
      simp only [Prod.mk_mul_mk, Prod.mk.injEq, true_and, mul_inv]
      rw [mul_assoc, mul_left_comm g₂⁻¹ g₁' g₂', ← mul_assoc]
  }, fun _ _ => rfl, fun h g g' => ?_⟩
  change ((h : G) * g, ((h : G) * g)⁻¹ * ((h : G) * g')) = ((h : G) * g, g⁻¹ * g')
  simp only [Prod.mk.injEq, true_and, mul_inv]
  rw [mul_assoc, mul_left_comm g⁻¹ (h : G) g', inv_mul_cancel_left]
