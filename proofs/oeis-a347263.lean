import OMAStatements.S_oeis_a347263

open OMA.S_oeis_a347263

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a347263.main) := by
  intro h
  have h1 : 0 < entry 1 1 := by decide
  have h2 : 0 < entry 2 1 := by decide
  have h3 := h.2 1 1 2 (by decide) (by decide) (by decide) h1 h2
    (by intro j hj hj'; omega)
  omega
