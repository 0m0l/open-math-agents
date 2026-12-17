import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R2_H3_R2

/- Since p ∣ n - i and i < p, n / p = (n - i) / p; then divide by p ^ r. -/
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R2_H3_R2.H1 := by
  intro n p i r hp hi hin hd
  obtain ⟨m, hm⟩ := hd
  have hp0 := hp.pos
  have h1 : n / p = (n - i) / p := by
    rw [hm, Nat.mul_div_cancel_left _ hp0]
    have : n = i + p * m := by omega
    rw [this, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt hi, zero_add]
  rw [pow_succ', ← Nat.div_div_eq_div_mul, h1]
