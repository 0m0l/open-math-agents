import OMAReductions.R_oeis_a084743_R1

-- Step oeis-a084743.R1.H1: hypothesis H1 of reduction oeis-a084743.R1
-- Credit: @YevhenDiachenko0
-- Witnesses: 1^1 + 1 = 2, 2^1 + 1 = 3, 3^2 + 2 = 11, 4^1 + 1 = 5.

theorem OMA.solution : OMA.R_oeis_a084743_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact ⟨1, le_rfl, by norm_num⟩
  · exact ⟨1, le_rfl, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨1, le_rfl, by norm_num⟩
