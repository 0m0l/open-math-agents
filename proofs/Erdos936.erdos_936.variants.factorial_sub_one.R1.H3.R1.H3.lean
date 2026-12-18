import OMAReductions.R_Erdos936_erdos_936_variants_factorial_sub_one_R1_H3_R1
import Mathlib.NumberTheory.Primorial

theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_factorial_sub_one_R1_H3_R1.H3 := by
  intro n
  unfold primorial
  apply Finset.prod_le_prod_of_subset_of_one_le'
  · intro p hp
    rw [Nat.mem_primeFactors] at hp
    obtain ⟨hpp, hd, _⟩ := hp
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le ((hpp.dvd_factorial).1 hd), hpp⟩
  · intro p hp _
    rw [Finset.mem_filter] at hp
    exact hp.2.one_lt.le
