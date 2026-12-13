import OMAStatements.S_oeis_a227369

open OMA.S_oeis_a227369

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a227369.main) := by
  intro h
  have hn := h 3
  have hl : newPosition 3 = 4 := by decide
  have hr : newSum (leastCode 3) = 6 := by decide
  rw [hl, hr] at hn
  omega
