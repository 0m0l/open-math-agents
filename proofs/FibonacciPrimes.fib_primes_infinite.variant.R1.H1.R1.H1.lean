import OMAReductions.R_FibonacciPrimes_fib_primes_infinite_variant_R1_H1_R1
import Mathlib

/-! Infinitely many primes `p` with `fib p` prime give infinitely many Fibonacci primes,
since `p ≤ fib p` for `p ≥ 5`. -/

theorem OMA.solution : OMA.R_FibonacciPrimes_fib_primes_infinite_variant_R1_H1_R1.H1 := by
  intro h
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨p, hNp, h5, _, hfp⟩ := h a
  refine ⟨p.fib, ⟨⟨p, rfl⟩, hfp⟩, ?_⟩
  have := Nat.le_fib_self h5
  omega
