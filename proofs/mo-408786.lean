import OMAStatements.S_mo_408786
/-- Pointwise bound by the sup norm and the norm triangle inequality. -/
theorem OMA.solution : type_of% @OMA.S_mo_408786.main := fun _ _ f g => ⟨fun x => f.norm_coe_le_norm x, norm_add_le f g⟩
