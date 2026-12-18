import OMAStatements.S_mo_177396

theorem OMA.solution : type_of% @OMA.S_mo_177396.main := by
  intro z
  simp only [norm_pow]
  constructor
  · rintro ⟨C, h⟩
    by_contra! hz
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hz
    exact hn.not_ge (h n)
  · exact fun hz => ⟨1, fun _ => pow_le_one₀ (norm_nonneg z) hz⟩
