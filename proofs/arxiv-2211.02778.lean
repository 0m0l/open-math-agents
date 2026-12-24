import OMAStatements.S_arxiv_2211_02778

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_02778.main := by
  intro d A B p₁ p₂ hp₁ hp₁₂ x₁ x₂ hmax₁ hmax₂
  have h1 := hmax₁ x₂
  have h2 := hmax₂ x₁
  nlinarith
