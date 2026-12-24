import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R3_H3_R3

section
open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R3_H3_R3.H1 := by
  intro n hn
  obtain ⟨h0, h⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod h0.ne'] at h
  refine ⟨Nat.mem_primeFactors.2 ⟨Nat.prime_two, by_contra fun c => ?_, h0.ne'⟩, ?_⟩
  · rcases small_two_exponent hn (by simp [Nat.factorization_eq_zero_of_not_dvd c]) with
      rfl | rfl | rfl <;> omega
  · have := (Finset.prod_dvd_prod_of_dvd (fun _ => 2) _ fun p hp =>
      (odd_one.add_odd ((Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).odd_of_ne_two
        (Finset.ne_of_mem_erase hp)).pow).two_dvd).trans
      ((Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset 2 _)).trans h.dvd)
    rw [Finset.prod_const, Nat.prime_two.pow_dvd_iff_le_factorization (by omega),
      Nat.factorization_mul two_ne_zero h0.ne'] at this
    simp [Nat.prime_two.factorization_self] at this
    omega

end
