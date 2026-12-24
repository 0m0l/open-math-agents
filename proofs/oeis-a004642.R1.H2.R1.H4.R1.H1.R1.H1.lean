import OMAReductions.R_oeis_a004642_R1_H2_R1_H4_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a004642_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro n heven _ hmem
  obtain ⟨k, rfl⟩ := heven
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h <;> omega
