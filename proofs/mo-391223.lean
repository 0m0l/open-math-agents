import OMAStatements.S_mo_391223

open OMA.S_mo_391223

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_391223.main) := by
  rintro ⟨dlog, h⟩
  have hp : Nat.Prime 3 := by decide
  have h0 := h 3 10 3 0 hp (by decide) (by decide)
  have h3 := h 3 10 3 3 hp (by decide) (by decide)
  norm_num at h0 h3
  omega
