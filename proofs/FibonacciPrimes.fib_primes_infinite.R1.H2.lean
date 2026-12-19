import OMAReductions.R_FibonacciPrimes_fib_primes_infinite_R1

-- Step FibonacciPrimes.fib_primes_infinite.R1.H2: hypothesis H2 of reduction FibonacciPrimes.fib_primes_infinite.R1
-- Credit: @keiichisince1986-bot
-- H2 := {n : ℕ | n.fib.Prime}.Infinite ↔     {n : ℕ | (∃ m : ℕ, m.fib = n) ∧ n.Prime}.Infinite

theorem OMA.solution : OMA.R_FibonacciPrimes_fib_primes_infinite_R1.H2 :=
  FibonacciPrimes.indices_infinite_iff_fib_primes_infinite
