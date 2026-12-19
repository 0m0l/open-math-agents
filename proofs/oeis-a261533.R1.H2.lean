import OMAReductions.R_oeis_a261533_R1

-- Credit: @vavo
theorem OMA.solution : OMA.R_oeis_a261533_R1.H2 := by
  intro k _ hp hgap
  exact ⟨Nat.prime_nth_prime (k - 1), hp, hgap⟩
