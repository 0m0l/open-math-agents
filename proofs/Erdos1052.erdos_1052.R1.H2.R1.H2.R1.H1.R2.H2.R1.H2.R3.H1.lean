import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R3

section
open OMA.R_Erdos1052_erdos_1052_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R3.H1 := by
  intro n hn
  have k := card_odd_primeFactors_le hn
  rw [Finset.filter_ne', ← Nat.factorization_def n Nat.prime_two] at k
  refine ⟨Nat.mem_primeFactors.2 ⟨Nat.prime_two, by_contra fun c => ?_, hn.2.ne'⟩, k⟩
  have h := prod_eq_two_mul hn
  have e := prod_primeFactors_pow_self hn.2.ne'
  rw [Finset.erase_eq_of_notMem (c ∘ Nat.dvd_of_mem_primeFactors),
    Nat.factorization_eq_zero_of_not_dvd c] at k
  obtain ⟨x, q⟩ := Finset.card_le_one_iff_subset_singleton.1 k
  rcases Finset.subset_singleton_iff.1 q with q | q <;> simp [q] at h e
  · omega
  · obtain rfl : n = 1 := by omega
    simp at q

end
