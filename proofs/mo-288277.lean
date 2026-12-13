import OMAStatements.S_mo_288277
-- Single term: the closure inclusion via AddSubgroup.closure_le and Or.imp, uniqueness via QuotientAddGroup.induction_on.
theorem OMA.solution : type_of% @OMA.S_mo_288277.main := fun R' R p hp hR =>
  ⟨QuotientAddGroup.map _ _ p ((AddSubgroup.closure_le _).2 fun _ h => AddSubgroup.subset_closure (h.imp (@hR _) fun ⟨i, x, e⟩ => ⟨i, p x, e ▸ by simp [hp]⟩)), fun _ => rfl, fun v hv => AddMonoidHom.ext fun q => QuotientAddGroup.induction_on q hv⟩
