import OMAReductions.R_oeis_a127329_R1_H2_R1

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a127329_R1_H2_R1.H1 := by
  intro q h _ _ _
  obtain ⟨k, rfl⟩ : ∃ k, q = 6 * k + 5 := ⟨q / 6, by omega⟩
  have : k < 4000 := by omega
  refine (?_ : ∃ p ∈ [3, 5, 11, 17, 23, 29, 47, 59, 83, 167, 491, 653], _).elim fun p h => ⟨6 * k + 5 - p, h.2⟩
  interval_cases k <;> norm_num at h <;> norm_num
