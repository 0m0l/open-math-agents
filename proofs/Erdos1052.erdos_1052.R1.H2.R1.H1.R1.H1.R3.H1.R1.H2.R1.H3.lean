import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R1_H2_R1.H3 := by
  intro n hn _ _ _ hv
  have h0 := hn.2.ne'
  have hA := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hB := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self h0
  rw [← Finset.mul_prod_erase _ _ (Nat.mem_primeFactors.2 ⟨Nat.prime_two,
    dvd_of_one_le_padicValNat (by omega), h0⟩), Nat.factorization_def n Nat.prime_two] at hA hB
  qify at hA hB
  rw [Finset.prod_congr rfl fun (p : ℕ) hp => show 1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p =
      (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p by
    have := Nat.pos_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    field_simp; ring, Finset.prod_div_distrib]
  have : ∏ p ∈ n.primeFactors.erase 2, (p : ℚ) ^ n.factorization p ≠ 0 := fun h =>
    h0 (by simpa [h] using hB.symm)
  field_simp
  linear_combination hA - 2 * hB
