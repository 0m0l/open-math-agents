import OMAReductions.R_oeis_a242085_R1
-- Credit: @jeonbik
theorem OMA.solution : OMA.R_oeis_a242085_R1.H1 := by
  intro n h1 h4
  unfold OMA.S_oeis_a242085.a
  interval_cases n
  · exact lt_of_le_of_lt (Nat.sInf_le (show 1 ∈ _ from ⟨by norm_num, by norm_num, by norm_num⟩)) (by norm_num)
  · exact lt_of_le_of_lt (Nat.sInf_le (show 2 ∈ _ from ⟨by norm_num, by norm_num, by norm_num⟩)) (by norm_num)
  · exact lt_of_le_of_lt (Nat.sInf_le (show 1 ∈ _ from ⟨by norm_num, by norm_num, by norm_num⟩)) (by norm_num)
  · exact lt_of_le_of_lt (Nat.sInf_le (show 2 ∈ _ from ⟨by norm_num, by norm_num, by norm_num⟩)) (by norm_num)
