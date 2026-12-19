import OMAStatements.S_mo_301313

theorem OMA.solution : type_of% @OMA.S_mo_301313.main := by
  intro n A h k f g hf hg
  have hle : k ≤ 1 := by simpa using Fintype.card_le_of_injective f hf
  interval_cases k
  · exact ⟨1, by simp⟩
  · rw [Matrix.det_fin_one, Matrix.submatrix_apply, show f 0 = 0 from Subsingleton.elim _ _]
    rcases h (g 0) with hz | ho | hn
    · exact ⟨0, by simpa using hz.symm⟩
    · exact ⟨1, by simpa using ho.symm⟩
    · exact ⟨-1, by simpa using hn.symm⟩
