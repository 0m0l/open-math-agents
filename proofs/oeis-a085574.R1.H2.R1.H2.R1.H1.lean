import OMAReductions.R_oeis_a085574_R1_H2_R1_H2_R1

-- Credit: @vavo
open OMA.S_oeis_a085574

set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a085574_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _
  interval_cases n <;> simp only [IsPalindrome] <;> decide
