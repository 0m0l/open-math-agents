import OMAStatements.S_mo_506150

open OMA.S_mo_506150

theorem OMA.solution : type_of% @OMA.S_mo_506150.main := by
  intro n d v _ _
  classical
  have hA : IsAntichain (· ⊆ ·) (SetLike.coe (facets v)) := by
    intro s hs t ht hne hst
    simp only [Finset.mem_coe, facets, Finset.mem_filter] at hs ht
    exact hne (hs.2.2 t ht.2.1 hst)
  have h := hA.sperner
  simpa using h
