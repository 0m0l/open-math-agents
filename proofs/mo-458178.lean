import OMAStatements.S_mo_458178

theorem OMA.solution : type_of% @OMA.S_mo_458178.main := by
  rintro Level lt U ⟨e⟩
  exact U.botElim₁ (e U.topIntro₀)
