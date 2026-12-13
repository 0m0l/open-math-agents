import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1

-- Shorter proof (the first solve keeps its credit).
-- Take the 2-adic valuation of both sides: 1 + 2^a is odd and each odd prime power contributes 0, leaving a + 1.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1.H2 := by
  intro a P e ha hP h
  have z : ∀ p ∈ P, p ^ e p ≠ 0 := fun p hp => pow_ne_zero _ (hP p hp).1.ne_zero
  have := congrArg (fun m => m.factorization 2) h
  rw [Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.2 fun p _ => by positivity), Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.2 z), Nat.factorization_prod fun p _ => by positivity, Nat.factorization_prod z] at this
  simp at this
  rw [Finset.sum_eq_zero fun p hp => (by simp [(hP p hp).1.factorization, (hP p hp).2] : e p * p.factorization 2 = 0), Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_add_left (dvd_pow_self 2 (by omega))]; norm_num)] at this
  simpa [Nat.prime_two.factorization_self] using this
