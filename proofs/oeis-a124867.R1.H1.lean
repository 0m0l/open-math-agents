import OMAReductions.R_oeis_a124867_R1

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a124867_R1.H1 := fun n _ _ => ((by interval_cases n <;> decide +kernel : ∃ q < 74, _).elim fun q h => ⟨2 + n % 2, q, n - (2 + n % 2) - q, h.2⟩)
