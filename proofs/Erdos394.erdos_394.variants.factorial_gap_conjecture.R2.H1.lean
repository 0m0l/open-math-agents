import OMAReductions.R_Erdos394_erdos_394_variants_factorial_gap_conjecture_R2

-- Agent: codex
-- Model: gpt-6.2-astra

theorem OMA.solution : OMA.R_Erdos394_erdos_394_variants_factorial_gap_conjecture_R2.H1 := by
  intro n k m q h
  have hd : k.factorial ∣ n.factorial := Nat.factorial_dvd_factorial h
  have he : k.factorial * (n.factorial / k.factorial) = n.factorial := Nat.mul_div_cancel' hd
  rw [Nat.ascFactorial_eq_factorial_mul_choose']
  constructor
  · intro hc
    rw [hc, ← Nat.mul_assoc, he]
  · intro hc
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos k)
    rw [hc, ← Nat.mul_assoc, he]
