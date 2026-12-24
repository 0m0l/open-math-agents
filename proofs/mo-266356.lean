import OMAStatements.S_mo_266356

theorem OMA.solution : type_of% @OMA.S_mo_266356.main := by
  intro V E inc color h
  refine ⟨fun v => h v 0, ?_⟩
  intro v
  obtain ⟨a, ⟨ha, ca⟩, ua⟩ := h v 1
  obtain ⟨b, ⟨hb, cb⟩, ub⟩ := h v 2
  refine ⟨a, b, ?_, ha, hb, ?_⟩
  · rintro rfl
    omega
  · intro e
    constructor
    · rintro ⟨he, hn⟩
      have hc : color e = 1 ∨ color e = 2 := by omega
      rcases hc with hc | hc
      · exact Or.inl (ua e ⟨he, hc⟩)
      · exact Or.inr (ub e ⟨he, hc⟩)
    · rintro (rfl | rfl)
      · exact ⟨ha, by rw [ca]; decide⟩
      · exact ⟨hb, by rw [cb]; decide⟩
