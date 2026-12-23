import OMAReductions.R_mo_354786_R1

/-- H2: Euclid's theorem gives a prime larger than any M >= 1000. -/
theorem OMA.solution : OMA.R_mo_354786_R1.H2 := by
  intro M hM
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (M + 1)
  exact ⟨p, by omega, hpp⟩
