import OMAReductions.R_oeis_a000954_R1

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a000954_R1.H1 := by
  intro n _ h _
  refine (?_ : ∃ p ∈ [2, 3, 5, 7, 17, 19, 41, 67, 139, 317], _).elim fun p h => ⟨p, n - p, h.2⟩
  interval_cases n <;> norm_num at h <;> norm_num
