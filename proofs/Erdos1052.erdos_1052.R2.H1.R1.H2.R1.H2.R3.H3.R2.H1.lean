import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R3_H3_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R3_H3_R2.H1 := fun p e hp h2 h => by
  have : (1 + p ^ e) % 4 = 2 := by
    rcases Nat.odd_mod_four_iff.1 (Nat.odd_iff.1 (hp.odd_of_ne_two h2)) with q | q <;> rcases h with ⟨r, rfl⟩ | h <;> simp_all [Nat.add_mod, Nat.pow_mod, ← two_mul, pow_mul]
  rw [show 1 + p ^ e = 2 * ((1 + p ^ e) / 2) by omega, Nat.factorization_mul (by omega) (by omega)]
  simp [Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ (1 + p ^ e) / 2), Nat.prime_two.factorization_self]
