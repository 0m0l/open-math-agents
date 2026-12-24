import OMAStatements.S_mo_506150

open OMA.S_mo_506150 in
theorem OMA.solution : type_of% @OMA.S_mo_506150.main := by
  intro n d v _ _
  classical
  have hA : IsAntichain (· ⊆ ·) (SetLike.coe (facets v)) := by
    intro s hs t ht hne hst
    simp [facets] at hs ht
    exact hne (hs.2 t ht.1 hst)
  simpa using hA.sperner
