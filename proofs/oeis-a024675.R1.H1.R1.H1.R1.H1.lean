import OMAReductions.R_oeis_a024675_R1_H1_R1_H1_R1
import Mathlib

-- Step oeis-a024675.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a024675.R1.H1.R1.H1.R1
-- For n = 1 the left sum is min (v₂ (d 1)) 1 with d 1 = (5 - 3) / 2 = 1, so it is 0.

theorem OMA.solution : OMA.R_oeis_a024675_R1_H1_R1_H1_R1.H1 := by
  intro n _ hn
  subst hn
  have hd : OMA.S_oeis_a024675.d 1 = 1 := by
    norm_num [OMA.S_oeis_a024675.d, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]
  rw [Finset.Icc_self, Finset.sum_singleton, Finset.sum_singleton, hd, Nat.factorization_one]
  simp
