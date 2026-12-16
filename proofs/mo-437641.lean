import OMAStatements.S_mo_437641

open OMA.S_mo_437641

-- In Bool, adjoining bottom to the singleton top makes it span.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_437641.main) := by
  intro h
  have := h Bool ⊤ {⊤} (by simp [Set.disjoint_singleton_left, compls, isCompl_iff])
  simp [Spans, sInf_insert, sSup_insert] at this
