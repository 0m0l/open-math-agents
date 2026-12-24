import OMAReductions.R_mo_133771_R1_H2_R1

theorem OMA.solution : OMA.R_mo_133771_R1_H2_R1.H2 := by
  intro C sC _ _ _ D_P _ _ _ hlocal _
  refine ⟨1, by decide, ?_⟩
  intro c
  rcases hlocal with ⟨q, hq, he⟩ | he
  · left
    refine ⟨q, hq, ?_⟩
    intro ι h
    obtain ⟨Q, _⟩ := h
    exact he.false Q
  · right
    intro ι h
    obtain ⟨Q, _⟩ := h
    exact he.false Q
