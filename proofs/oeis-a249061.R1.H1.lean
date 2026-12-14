import OMAReductions.R_oeis_a249061_R1

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a249061_R1.H1 := by
  intro n _
  refine (?_ : ∃ k ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 18, 19, 22, 24, 31, 32, 37, 42, 48, 67, 88, 91, 457], _).imp fun _ => (·.2)
  interval_cases n <;> norm_num
