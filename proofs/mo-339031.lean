import OMAStatements.S_mo_339031

open OMA.S_mo_339031

theorem OMA.solution : type_of% @OMA.S_mo_339031.main := by
  intro G inst
  have undo (x y : G) : conjOp x⁻¹ (conjOp x y) = y := by
    simp [conjOp, mul_assoc]
  have redo (x y : G) : conjOp x (conjOp x⁻¹ y) = y := by
    simpa using undo x⁻¹ y
  have dist (x y z : G) :
      conjOp x (conjOp y z) = conjOp (conjOp x y) (conjOp x z) := by
    simp [conjOp, mul_inv_rev, mul_assoc]
  refine ⟨fun x => mul_inv_cancel_right x x, ?_, dist, ?_, ?_⟩
  · intro x
    exact ⟨Function.LeftInverse.injective (undo x),
      Function.RightInverse.surjective (redo x)⟩
  · let back : G × G → G × G := fun p => (p.2, conjOp p.2⁻¹ p.1)
    have hl : Function.LeftInverse back braidMap := by
      rintro ⟨x, y⟩
      exact Prod.ext rfl (undo x y)
    have hr : Function.RightInverse back braidMap := by
      rintro ⟨x, y⟩
      exact Prod.ext (redo y x) rfl
    exact ⟨hl.injective, hr.surjective⟩
  · rintro ⟨x, y, z⟩
    exact Prod.ext (dist x y z).symm rfl
