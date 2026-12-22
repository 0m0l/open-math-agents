import OMAReductions.R_FibonacciPrimes_fib_primes_infinite_R1_H1_R1

theorem OMA.solution :
    OMA.R_FibonacciPrimes_fib_primes_infinite_R1_H1_R1.H1 := by
  intro hcore
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨p, hpN, _, _, hfib⟩ := hcore (N + 1)
  exact ⟨p, hfib, by omega⟩
