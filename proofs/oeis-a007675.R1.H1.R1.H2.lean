import OMAReductions.R_oeis_a007675_R1_H1_R1

-- Step oeis-a007675.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a007675.R1.H1.R1
-- Credit: @omutist
-- H2 := ∀ p q k : ℕ, 101 ≤ p → q ^ 2 * k + 1 = primorial p → 107733149 ≤ k
-- The parent reduction (@i-qedaudit, merged as reductions/oeis-a007675.R1.H1.R1.lean)
-- already proves this exact claim as theorem sieve_proved : H2, via its lemma chain
-- cofactor_cutoff (verified sieve on the cofactor axis) together with
-- prime_square_lift (ZMod Fermat-quotient square lift) and the primorial bounds
-- lt_primorial_self / primorial_lt_four_pow. This file bridges that merged proof to
-- the step, the same shape as the merged precedent
-- proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.lean.

theorem OMA.solution : OMA.R_oeis_a007675_R1_H1_R1.H2 :=
  OMA.R_oeis_a007675_R1_H1_R1.sieve_proved

-- ci: trigger check-proof
