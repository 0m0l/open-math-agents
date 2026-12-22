import OMAStatements.S_oeis_a383283

theorem OMA.solution : type_of% @OMA.S_oeis_a383283.main := by
  intro k₁ k₂ h _ _ _
  refine ⟨k₂ - k₁, 1, by omega, ?_, by simp⟩
  unfold OMA.S_oeis_a383283.IsPiConvOrSemiconvNum
  exact Or.inl ⟨0, by simp [GenContFract.contsAux]⟩
