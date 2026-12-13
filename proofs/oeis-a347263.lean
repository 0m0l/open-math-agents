import OMAStatements.S_oeis_a347263

open OMA.S_oeis_a347263

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a347263.main) := by
  intro h
  have intermediate (i : ℕ) (hl : 6 < i) (hr : i < 9) : entry i 2 = 0 := by
    interval_cases i <;> decide
  have hg := h.2 2 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) intermediate
  norm_num at hg
