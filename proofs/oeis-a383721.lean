import OMAStatements.S_oeis_a383721

open OMA.S_oeis_a383721 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a383721.main) := fun h => by
  obtain ⟨x, ⟨h3, h4⟩, hx⟩ := intermediate_value_Ioo' (f := area 1) (by norm_num : (3 : ℝ) ≤ 4)
    (by unfold area; fun_prop) (show (1 : ℝ) ∈ _ by
      norm_num [area]; linarith [Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 17)])
  obtain ⟨m, -, rfl⟩ := h 1 one_pos x (by linarith) (by norm_num; linarith) 1 (by simpa using hx)
  norm_cast at h3 h4
  omega
