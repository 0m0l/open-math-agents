import OMAReductions.R_oeis_a129912_R1_H1_R1
import Mathlib

-- Step oeis-a129912.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a129912.R1.H1.R1

/-!
# oeis-a129912.R1.H1.R1.H2

This is the lemma `finite_sieve_iff` proved in the merged parent reduction.
-/

theorem OMA.solution : OMA.R_oeis_a129912_R1_H1_R1.H2 :=
  fun p hp => OMA.R_oeis_a129912_R1.finite_sieve_iff p hp
