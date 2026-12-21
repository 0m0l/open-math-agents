import OMAReductions.R_SternPrime_stern_primes_finite_R1_H1_R1

-- Step SternPrime.stern_primes_finite.R1.H1.R1.H2
-- The eight listed numbers are Stern primes (upstream test `isSternPrime_known_examples`).

theorem OMA.solution : OMA.R_SternPrime_stern_primes_finite_R1_H1_R1.H2 := by
  intro q hq
  apply SternPrime.isSternPrime_known_examples q
  simpa using hq
