import OMAReductions.R_EuclidNumbers_euclid_numbers_are_square_free_R1_H2_R1
import Mathlib

/-! The small Euclid numbers are squarefree. At later indices a squared prime
divisor would put the product of the preceding primes in the residue class of −1. -/

open Finset EuclidNumbers

theorem OMA.solution : OMA.R_EuclidNumbers_euclid_numbers_are_square_free_R1_H2_R1.H1 := by
  intro exclude n q hq hbound hdvd
  by_cases hn : 6 ≤ n
  · have hsize := Nat.le_of_dvd (show 0 < Euclid n by unfold Euclid; omega) hdvd
    apply exclude n q hn hq hbound hsize
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    simpa [Euclid,Nat.cast_prod,add_eq_zero_iff_eq_neg'] using hz
  · have hsmall : Squarefree (Euclid n) := by
      apply Nat.Prime.squarefree
      interval_cases n <;> norm_num [Euclid, Finset.prod_range_succ]
    exact Nat.squarefree_iff_prime_squarefree.mp hsmall q hq (by simpa [sq] using hdvd)
