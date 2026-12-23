import OMAReductions.R_Taxicab_taxicab_for_5_2_n_R1

-- Step Taxicab.taxicab_for_5_2_n.R1.H2: hypothesis H2 of reduction Taxicab.taxicab_for_5_2_n.R1
-- Credit: @derek1403
-- The `n = 2` witness is itself a witness of the existential statement.

theorem OMA.solution : OMA.R_Taxicab_taxicab_for_5_2_n_R1.H2 := by
  rintro ⟨x, hx⟩
  exact ⟨2, le_rfl, x, hx⟩
