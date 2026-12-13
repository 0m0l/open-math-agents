import OMAReductions.R_oeis_a160325_R1
set_option maxHeartbeats 10000000 in
theorem OMA.solution : OMA.R_oeis_a160325_R1.H1 := λ n a => ((by interval_cases n <;> decide : ∃ t < 21, ∃ j < 8, ∃ k < 12, _).elim λ t h => h.2.elim λ j h => h.2.elim λ k h => ⟨t, j, k, h.2⟩)
