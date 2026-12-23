import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R2

/-! Proof of `Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R3.H2.R2.H2`. -/

-- Credit: @Lexovian

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R2.H2 := by
  intro p n i hp hi hle hdvd hcb
  have : Fact p.Prime := ⟨hp⟩
  set m := (n - i) / p
  have hn : n = p * m + i := by
    have hmul : p * m = n - i := Nat.mul_div_cancel' hdvd
    omega
  have hn_div : n / p = m := by
    rw [hn, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega)]
    omega
  have h2n_div : 2 * n / p = 2 * m := by
    have h2n : 2 * n = p * (2 * m) + 2 * i := by
      rw [hn]
      ring
    rw [h2n, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hi]
    omega
  have hlucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 * n) (k := n) (p := p)
  rw [h2n_div, hn_div] at hlucas
  rw [Nat.centralBinom_eq_two_mul_choose] at hcb ⊢
  exact (Nat.dvd_iff_mod_eq_zero).mpr (by
    rw [Nat.ModEq] at hlucas
    rw [hlucas, Nat.mul_mod, Nat.dvd_iff_mod_eq_zero.mp hcb]
    simp)
