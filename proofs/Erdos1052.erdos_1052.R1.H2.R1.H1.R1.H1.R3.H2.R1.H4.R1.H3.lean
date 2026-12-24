import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H2_R1_H4_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H2_R1_H4_R1.H3 := by
  intro n hn _ he _ _ _ _ _ _ _ _ hv
  have h0 := hn.2.ne'
  have hA := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hB := Nat.prod_primeFactors_pow_factorization h0
  rw [← Finset.mul_prod_erase _ _ (Nat.mem_primeFactors.2 ⟨Nat.prime_two,
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn, h0⟩), Nat.factorization_def n Nat.prime_two] at hA hB
  refine ⟨?_, fun q hq => ?_, ?_⟩
  · qify at hA hB
    rw [Finset.prod_congr rfl fun (p : ℕ) hp => show 1 + 1 / (p : ℚ) ^ n.factorization p =
        (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p by
      have := Nat.pos_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
      field_simp; ring, Finset.prod_div_distrib,
      div_eq_div_iff (fun h => h0 (by simpa [h] using hB)) (by positivity)]
    linear_combination hA + 2 * hB
  · rw [← Finset.mul_prod_erase _ _ hq] at hA
    exact (Nat.coprime_add_self_right.2 (Nat.coprime_one_right _)).dvd_of_dvd_mul_left
      (by rw [mul_left_comm, hA]; exact (Nat.ordProj_dvd n q).mul_left 2)
  · rw [Finset.card_filter, Finset.card_filter, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.add_sum_erase (a := 3) _ _
      (by simp [h0, Nat.prime_three, Nat.dvd_of_factorization_pos (by omega : n.factorization 3 ≠ 0)])]
    split_ifs <;> exact (add_le_add_right (Finset.sum_le_sum fun p hp =>
      (Nat.prime_two.pow_dvd_iff_le_factorization (n := 1 + p) (by omega)).1 (by
        simp at hp
        have := hp.2.2.1.eq_two_or_odd
        split_ifs <;> omega)) _).trans (by omega)
