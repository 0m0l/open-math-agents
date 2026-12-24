import OMAStatements.S_mo_150568

-- Problem: MO 150568 (ζ has no zeros in the half-plane Re s ≥ 1)
-- Credit: @dashu-code

theorem OMA.solution : type_of% @OMA.S_mo_150568.main :=
  fun _ hs => riemannZeta_ne_zero_of_one_le_re hs
