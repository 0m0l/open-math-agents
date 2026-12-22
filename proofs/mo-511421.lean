import OMAStatements.S_mo_511421

theorem OMA.solution : type_of% @OMA.S_mo_511421.main := by
  intro R _ _ A₁ A₂ A₃ h h₁ h₂ h₃
  refine ⟨?_, ?_, ?_⟩
  · intro x₁ x₂ x₃ x₄
    simp [OMA.S_mo_511421.gaugeTransform1, h₁ x₁ x₂ x₃ x₄]
  · intro x₂ x₃ x₄
    simp [OMA.S_mo_511421.gaugeTransform2, h₂ x₂ x₃ x₄]
  · intro x₃ x₄
    simp [OMA.S_mo_511421.gaugeTransform3, h₃ x₃ x₄]
