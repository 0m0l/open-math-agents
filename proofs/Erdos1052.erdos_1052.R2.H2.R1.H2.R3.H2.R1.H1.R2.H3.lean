import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H1_R2.H3 := by
  intro P e
  have hpos : ∏ p ∈ P, (1 + p ^ e p) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p _
    omega
  rw [← Nat.prime_three.pow_dvd_iff_le_factorization hpos]
  have hdvd1 : 3 ^ (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ∣
      ∏ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨hp3, k, hk⟩
    have hmod : (1 + p ^ e p) % 3 = 0 := by
      rw [hk, pow_add, pow_one, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
      rw [Nat.pow_mod p 2 3, hp3]
      norm_num
    exact Nat.dvd_of_mod_eq_zero hmod
  have hdvd2 : ∏ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p) ∣
      ∏ p ∈ P, (1 + p ^ e p) := by
    rw [← Finset.prod_sdiff (Finset.filter_subset (fun p => p % 3 = 2 ∧ Odd (e p)) P)]
    exact dvd_mul_left _ _
  exact dvd_trans hdvd1 hdvd2
