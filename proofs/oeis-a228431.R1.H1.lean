import OMAReductions.R_oeis_a228431_R1

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a228431_R1.H1 := by
  intro n _ _
  refine (?_ : ∃ y ∈ [1, 2, 4, 6, 7, 10, 16, 19, 34, 40, 49, 58, 61, 64, 73, 76, 79, 82, 94, 97, 103, 136, 211, 262], _).elim fun y h => ⟨n - y, y, h.2⟩
  interval_cases n <;> norm_num
