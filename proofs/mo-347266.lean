import OMAStatements.S_mo_347266

open OMA.S_mo_347266

theorem OMA.solution : type_of% @OMA.S_mo_347266.main := by
  intro R V M _ _ _ _ _ n X α
  ext v
  change α (Fin.cons X (Fin.cons X v)) = 0
  exact α.map_eq_zero_of_eq (Fin.cons X (Fin.cons X v)) (i := 0) (j := 1) rfl Fin.zero_ne_one
