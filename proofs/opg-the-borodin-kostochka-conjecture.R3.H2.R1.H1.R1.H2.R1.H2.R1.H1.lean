import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro V G h
  obtain ⟨F, ⟨S, hS⟩, step⟩ := h
  obtain ⟨T, hT, leftColor, _⟩ := (step S hS).2
  obtain ⟨U, _, rightColor, preserve⟩ := (step Tᶜ (step T hT).1).2
  have other : (G.induce (Tᶜᶜ : Set V)).Colorable 4 := by
    rw [compl_compl]
    exact leftColor
  exact ⟨U, rightColor, preserve other⟩
