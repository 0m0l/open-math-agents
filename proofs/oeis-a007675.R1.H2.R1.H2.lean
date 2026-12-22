import OMAReductions.R_oeis_a007675_R1_H2_R1

-- Step oeis-a007675.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a007675.R1.H2.R1
-- Credit: @omutist
-- H2 := forall p q k : Nat, 101 <= p -> q^2*k=primorial p+1 ->
--   (if 103 <= p (and) (primorial p+1)%8=3 then 24863186371 else 9248561191) <= k
-- The parent reduction (merged as reductions/oeis-a007675.R1.H2.R1.lean) already
-- proves this exact claim as theorem sieve_proved : H2, via its lemma chain:
-- cofactor_cutoff feeds on cofactor_spectrum (the eight-value cofactor sieve through
-- the larger endpoint) and the Euclid-style prime-existence lemmas local_primes_101 /
-- local_primes_103, with least_locally_possible_101 / least_locally_possible_103
-- supplying the IsLeast witnesses for the two cutoff constants. This file bridges
-- that merged, kernel-verified proof to the step, the same shape as the precedent
-- proofs/oeis-a007675.R1.H1.R1.H2.lean.

theorem OMA.solution : OMA.R_oeis_a007675_R1_H2_R1.H2 :=
  OMA.R_oeis_a007675_R1_H2_R1.sieve_proved
