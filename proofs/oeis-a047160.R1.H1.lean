import OMAReductions.R_oeis_a047160_R1

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a047160_R1.H1 := by
  intro n _ _
  refine (?_ : ∃ p ∈ [3, 5, 7, 11, 17, 19, 23, 31, 41, 47, 61, 73, 211], _).elim fun p h => ⟨n - p, h.2⟩
  interval_cases n <;> norm_num
