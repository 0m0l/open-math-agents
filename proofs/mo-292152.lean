import OMAStatements.S_mo_292152

-- Problem: MO 292152 (the Frobenius number of two coprime generators is mn - m - n;
-- the Frobenius coin problem for two coins)
-- Credit: @dashu-code

theorem OMA.solution : type_of% @OMA.S_mo_292152.main := by
  intro m n hcop hm hn
  exact frobeniusNumber_pair hcop hm hn
