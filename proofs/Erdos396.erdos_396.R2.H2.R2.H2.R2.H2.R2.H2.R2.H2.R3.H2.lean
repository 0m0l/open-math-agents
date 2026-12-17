import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R3

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R2.H2.R3.H2
/-! m % p^(r+1) = m % p^r + p^r · ((m / p^r) % p) (`Nat.mod_pow_succ`), and p ≤ 2·digit gives the bound. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R3.H2 := by
  intro p m r _ h
  rw [Nat.mod_pow_succ, pow_succ]
  have := Nat.mul_le_mul_left (p ^ r) h
  nlinarith [Nat.zero_le (m % p ^ r)]
