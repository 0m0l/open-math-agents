import OMAStatements.S_oeis_a383721

open OMA.S_oeis_a383721 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a383721.main) := fun h => by
  have e : area 1 = fun x => 2 * (4 - x) * √(x ^ 2 + 8) := by ext; norm_num [area]
  obtain ⟨x, ⟨h3, h4⟩, hx⟩ := intermediate_value_Ioo' (f := area 1) (by norm_num : (3 : ℝ) ≤ 4)
    (by rw [e]; fun_prop) (show (5 : ℝ) ∈ _ by
      norm_num [e]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17), Real.sqrt_nonneg 17])
  obtain ⟨m, -, rfl⟩ := h 1 one_pos x (by linarith) (by norm_num; linarith) 5 (by simp [hx])
  norm_cast at h3 h4
  omega
