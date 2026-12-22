import OMAReductions.R_opg_are_there_an_infinite_number_of_lucky_primes_R1

theorem OMA.solution : OMA.R_opg_are_there_an_infinite_number_of_lucky_primes_R1.H2 := by
  intro h
  exact h.mono fun _ hp => ⟨hp.1, hp.2.1⟩
