import OMAReductions.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R2_H1_R1

theorem OMA.solution : OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R2_H1_R1.H1 := by
  rintro x - rfl
  refine ⟨1002017, by simp only [Finset.mem_Ioo]; norm_num, ?_⟩
  exact (show Nat.Prime 1002017 by norm_num).isPrimePow
