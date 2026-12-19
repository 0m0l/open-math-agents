import OMAStatements.S_mo_403541

open OMA.S_mo_403541

theorem OMA.solution : type_of% @OMA.S_mo_403541.main := by
  refine ⟨rfl, ?_, [()], [(), ()], [()], by simp [evenWord]⟩
  intro u v hu hv
  simp only [evenWord, List.length_append] at hu hv ⊢
  omega
