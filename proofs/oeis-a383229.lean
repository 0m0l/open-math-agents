import OMAStatements.S_oeis_a383229

/-- `1` is the numerator of the pseudo-convergent `1/0`, since `contsAux 0 = ⟨1, 0⟩`. -/
lemma OMA.a383229_one : OMA.S_oeis_a383229.IsPiConvOrSemiconvNum 1 :=
  Or.inl ⟨0, by simp [GenContFract.contsAux]⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a383229.main := by
  intro k₁ k₂ h _ _ _
  exact ⟨k₂ - k₁, 1, by omega, OMA.a383229_one, (mul_one _).symm⟩
