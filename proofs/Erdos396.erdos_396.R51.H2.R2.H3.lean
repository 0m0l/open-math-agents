import OMAReductions.R_Erdos396_erdos_396_R51_H2_R2

-- Step Erdos396.erdos_396.R51.H2.R2.H3: hypothesis H3 of reduction Erdos396.erdos_396.R51.H2.R2
-- Witnesses: k = 0 → n = 1; k = 1 → n = 1599 (4 ∣ 1600 and 1599·1598 ∣ C(3198,1599)).

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R51_H2_R2.H3 := by
  intro k hk
  interval_cases k
  · refine ⟨1, by norm_num, ?_, ?_⟩
    · simp
    · simp [Nat.centralBinom]
  · refine ⟨1599, by norm_num, ?_, ?_⟩
    · have h2 : (1 + 1).factorial = 2 := rfl
      rw [h2, Nat.prime_two.primeFactors, Finset.prod_singleton,
        Nat.prime_two.factorization_self]
      norm_num
    · have hd : (1599 : ℕ).descFactorial (1 + 1) = 1599 * 1598 := by
        simp [Nat.descFactorial]
      rw [hd, Nat.centralBinom, Nat.choose_eq_factorial_div_factorial (by norm_num)]
      decide +kernel
