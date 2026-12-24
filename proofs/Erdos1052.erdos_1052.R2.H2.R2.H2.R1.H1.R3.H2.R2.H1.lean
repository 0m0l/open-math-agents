import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H2_R2

-- Shorter proof: ported from the twin step Erdos1052.erdos_1052.R3.H2.R3.H2 (identical hypothesis statement).
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H2_R2.H1 := by
  intro p e hp h2 h
  have h4 : p ^ e % 4 = 1 := by
    have := Nat.odd_iff.1 (hp.odd_of_ne_two h2)
    rcases h with ⟨r, rfl⟩ | h1
    · rw [← two_mul, pow_mul, Nat.pow_mod, Nat.pow_mod p]
      rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h | h <;> simp [h]
    · rw [Nat.pow_mod, h1]; simp
  have z : 1 + p ^ e ≠ 0 := by omega
  have e1 := Nat.prime_two.pow_dvd_iff_le_factorization (k := 1) z
  have e2 := Nat.prime_two.pow_dvd_iff_le_factorization (k := 2) z
  simp only [pow_one] at e1
  norm_num at e2
  omega
