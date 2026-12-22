import OMAStatements.S_mo_271382

open OMA.S_mo_271382 in
theorem OMA.solution : type_of% @OMA.S_mo_271382.main := by
  intro m n h ⟨y, hy⟩
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hz : Ideal.Quotient.mk (reln m) z = 0 := hy
  exact ⟨⟨Ideal.Quotient.mk (reln n) z, hz⟩, Subtype.ext rfl⟩
