import OMAStatements.S_mo_472221

theorem OMA.solution : type_of% @OMA.S_mo_472221.main := by
  rintro ⟨A, _, B, z, I, x, G, p, hp, hx, h, H⟩
  have hd := H 3 z ![x,1,1]
  rw [h, mul_one, mul_one, hx] at hd
  exact hp.not_dvd_one (by exact_mod_cast hd)
