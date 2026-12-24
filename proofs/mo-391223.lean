import OMAStatements.S_mo_391223

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_391223.main) := by
  rintro ⟨dlog, h⟩
  have h0 := h 2 1 2 0 Nat.prime_two one_pos two_pos
  have h1 := h 2 1 2 1 Nat.prime_two one_pos two_pos
  norm_num at h0 h1
  omega
