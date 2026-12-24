import OMAReductions.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_euclid_R2

-- Credit: @qwe75983
/-!
Formal Conjectures already proves that the sixth Euclid number is not prime.
For compositeness it remains to check that the defining product is positive.
-/

theorem OMA.solution : OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_euclid_R2.H1 := by
  refine ⟨?_, PrimorialPrime.not_primorialPrime_counterexamples.2⟩
  rw [EuclidNumbers.Euclid, lt_add_iff_pos_right]
  exact Finset.prod_pos fun i _ => (Nat.prime_nth_prime i).pos
