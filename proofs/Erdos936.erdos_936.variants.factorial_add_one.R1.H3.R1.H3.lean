import OMAReductions.R_Erdos936_erdos_936_variants_factorial_add_one_R1_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_factorial_add_one_R1_H3_R1.H3 := by
  intro n
  unfold primorial
  apply Finset.prod_le_prod_of_subset_of_one_le'
  · intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    rw [hpp.dvd_factorial] at hd
    simp [Finset.mem_filter, Finset.mem_range, hpp]
    omega
  · intro p hp _
    exact (Finset.mem_filter.mp hp).2.one_le
