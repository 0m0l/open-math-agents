import OMAStatements.S_mo_235586

theorem OMA.solution : type_of% @OMA.S_mo_235586.main := by
  intro a b
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h 1 0 ⟨1, by norm_num⟩
    exact ⟨n, by linarith⟩
  · rintro ⟨k, rfl⟩ x y ⟨n, hn⟩
    exact ⟨k * n, by push_cast; rw [← hn]; ring⟩
