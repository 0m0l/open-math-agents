import OMAStatements.S_mo_441174

open OMA.S_mo_441174

theorem OMA.solution : type_of% @OMA.S_mo_441174.main := by
  intro G A _ _
  exact (Abelianization.lift (G := G) (A := A)).symm.bijective
