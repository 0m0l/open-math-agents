import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R2.H2.R1
-- Shorter proof: q ^ r is coprime to 1 + q ^ r, hence to its divisor p. Credit: @markjspivey-xwisee
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R1.H1 := fun p q r hp h2 d => by
  rcases r with _ | r
  · simp_all [Nat.prime_dvd_prime_iff_eq hp Nat.prime_two]
  exact ⟨r.succ_pos, (Nat.coprime_pow_left_iff r.succ_pos q p).1 (.coprime_dvd_right d (by simp))⟩
