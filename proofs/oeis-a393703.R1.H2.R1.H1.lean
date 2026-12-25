import OMAReductions.R_oeis_a393703_R1_H2_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_oeis_a393703_R1_H2_R1.H1 := by
  intro M _ h
  exact ⟨2006, lt_of_le_of_lt h (by decide), by norm_num⟩
