import OMAReductions.R_oeis_a230261_R1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a230261_R1.H1 := by
  intro n _ _
  refine (?_ : ∃ q ∈ [2, 4, 16, 20, 24, 48, 88, 132], _).elim fun q h => ⟨2 * n - 1 - q, q, h.2⟩
  interval_cases n <;> norm_num
