import OMAStatements.S_mo_426292

open Matrix

-- One simp call: expand the block product, turn E y = C x into y = E⁻¹ C x (E is invertible),
-- then unfold ExistsUnique so the unique y collapses to E⁻¹ C x.
theorem OMA.solution : type_of% @OMA.S_mo_426292.main := fun m n _ A E C _ _ he b x => by
  simp [fromBlocks_mulVec, Sum.elim_eq_iff, neg_mulVec, add_neg_eq_zero, mulVec_mulVec, Matrix.mul_assoc, ExistsUnique,
    show ∀ y, E *ᵥ y = C *ᵥ x ↔ y = E⁻¹ *ᵥ C *ᵥ x from fun y => ⟨fun h => by simp [← h, mulVec_mulVec, nonsing_inv_mul _ he], by rintro rfl; simp [mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ he]⟩]
