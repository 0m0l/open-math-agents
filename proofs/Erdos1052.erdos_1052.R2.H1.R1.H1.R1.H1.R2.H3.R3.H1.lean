import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R2_H3_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R2_H3_R3.H1 := by
  intro p e
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]
  rcases Nat.even_or_odd' e with ⟨k, rfl | rfl⟩ <;> rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with h | h | h <;> simp [h, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
