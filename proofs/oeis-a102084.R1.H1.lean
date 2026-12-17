import OMAReductions.R_oeis_a102084_R1

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a102084_R1.H1 := by
  intro n _ _
  refine (?_ : ∃ p ∈ [2, 3, 5, 17, 19, 23, 37, 53, 61, 71, 73, 79, 89, 97], _).elim fun p h => ⟨p, 2 * n - p, h.2⟩
  interval_cases n <;> norm_num
