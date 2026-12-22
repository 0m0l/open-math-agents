import OMAReductions.R_oeis_a218654_R1

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a218654_R1.H1 := by
  intro n _ _
  refine (?_ : ∃ x ∈ [1, 2, 5, 7, 11, 13, 15, 19, 25, 59, 97, 113], _).elim fun x h => ⟨x, n - x, h.2⟩
  interval_cases n <;> norm_num
