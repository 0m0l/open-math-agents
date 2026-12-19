import OMAStatements.S_mse_2908755

open MeasureTheory

-- Upper bound from prob_le_one; any p is attained by p • dirac (1,1) + (1 - p) • dirac (0,0).
theorem OMA.solution : type_of% @OMA.S_mse_2908755.main := fun p =>
  ⟨fun ⟨_, _, e⟩ => e ▸ prob_le_one, fun hp => ⟨p • .dirac (1, 1) + (1 - p) • .dirac (0, 0), ⟨by simp [hp]⟩,
    by norm_num [OMA.S_mse_2908755.favorableCenters]⟩⟩
