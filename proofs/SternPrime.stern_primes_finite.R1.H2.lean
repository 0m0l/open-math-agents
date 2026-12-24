import OMAReductions.R_SternPrime_stern_primes_finite_R1

-- Step SternPrime.stern_primes_finite.R1.H2: hypothesis H2 of reduction SternPrime.stern_primes_finite.R1
-- Credit: @chrisneeley

theorem OMA.solution : OMA.R_SternPrime_stern_primes_finite_R1.H2 := by
  intro h
  have heq : {q : ℕ | SternPrime.IsSternPrime q} = ({2, 3, 17, 137, 227, 977, 1187, 1493} : Set ℕ) :=
    Set.ext h
  rw [heq]
  exact Set.toFinite _
