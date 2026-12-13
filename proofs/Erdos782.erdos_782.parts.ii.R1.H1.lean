import OMAReductions.R_Erdos782_erdos_782_parts_ii_R1
theorem OMA.solution : OMA.R_Erdos782_erdos_782_parts_ii_R1.H1 := by
  intro d hd
  refine ⟨1, fun i => if i.1 = 0 then 528 else 840, fun i => by dsimp; split_ifs <;> decide, ?_⟩
  rintro _ ⟨ε, rfl⟩
  interval_cases d <;> revert ε <;> decide +kernel
