import OMAReductions.R_oeis_a087243_R1

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a087243_R1.H1 := by
  intro n _ h _
  refine (?_ : ∃ q ∈ [3, 5, 7, 19, 31, 41, 53, 197, 211], _).elim fun q h => ⟨n + q, h.2⟩
  interval_cases n <;> norm_num at h <;> norm_num
