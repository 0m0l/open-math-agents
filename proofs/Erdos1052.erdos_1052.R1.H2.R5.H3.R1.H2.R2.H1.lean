import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R1_H2_R2

theorem oma_aux_four_pow_mod_three (k : ℕ) : 4 ^ k % 3 = 1 := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ]
    omega

theorem oma_aux_two_pow_even (k : ℕ) : (2 : ℕ) ^ (2 * k) = 4 ^ k := by
  rw [pow_mul]
  norm_num

theorem oma_aux_two_pow_odd (k : ℕ) : (2 : ℕ) ^ (2 * k + 1) = 4 ^ k * 2 := by
  rw [pow_succ, pow_mul]
  norm_num

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R1_H2_R2.H1 := by
  refine ⟨?_, ?_⟩
  · intro q e h
    have hq : q ^ e % 3 = (q % 3) ^ e % 3 := Nat.pow_mod q e 3
    have hcases : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' e
    · exfalso
      have h4 := oma_aux_four_pow_mod_three k
      rcases hcases with h0 | h1 | h2
      · rw [h0] at hq
        rcases Nat.eq_zero_or_pos k with hk | hk
        · subst hk
          norm_num at h
        · rw [zero_pow (by omega)] at hq
          generalize q ^ (2 * k) = x at h hq
          omega
      · rw [h1, one_pow] at hq
        generalize q ^ (2 * k) = x at h hq
        omega
      · rw [h2, oma_aux_two_pow_even] at hq
        generalize q ^ (2 * k) = x at h hq
        generalize 4 ^ k = y at hq h4
        omega
    · have h4 := oma_aux_four_pow_mod_three k
      rcases hcases with h0 | h1 | h2
      · exfalso
        rw [h0, zero_pow (by omega)] at hq
        generalize q ^ (2 * k + 1) = x at h hq
        omega
      · exfalso
        rw [h1, one_pow] at hq
        generalize q ^ (2 * k + 1) = x at h hq
        omega
      · exact ⟨h2, odd_two_mul_add_one k⟩
  · intro a ha
    obtain ⟨k, rfl⟩ := ha
    rw [oma_aux_two_pow_odd]
    have h4 := oma_aux_four_pow_mod_three k
    generalize 4 ^ k = y at h4 ⊢
    omega
