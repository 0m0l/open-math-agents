import OMAReductions.R_oeis_a401145_R1_H2_R1

set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_oeis_a401145_R1_H2_R1.H1 := by
  rintro n hlo hhi ⟨m, rfl⟩
  have lo : 2 ≤ m := by omega
  have hi : m ≤ 100 := by omega
  clear hlo hhi
  interval_cases m <;> first | (use 1; norm_num; done) | (use 3; norm_num; done) | (use 5; norm_num; done) | (use 7; norm_num; done) | (use 9; norm_num; done) | (use 11; norm_num; done) | (use 15; norm_num; done) | (use 19; norm_num; done) | (use 21; norm_num; done) | (use 23; norm_num)
