import OMAStatements.S_mo_81250

theorem OMA.solution : type_of% @OMA.S_mo_81250.main := by
  intro n a w hw
  refine ⟨fun i => ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩, fun f hf => ?_⟩
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i)
  obtain ⟨h0, h1⟩ := hf i
  rcases le_total (a i) 0 with ha | ha
  · rw [max_eq_left ha, min_eq_right zero_le_one]
    nlinarith
  · rw [max_eq_right ha]
    rcases le_total (a i) 1 with hb | hb
    · rw [min_eq_right hb]; nlinarith
    · rw [min_eq_left hb]; nlinarith
