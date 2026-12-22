import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1

-- Shorter proof (the first solve keeps its credit).
-- A carry at level j (p^j <= 2 (n mod p^j), j <= log_p 2n) makes Kummer's count for C(2n, n) positive.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1.H1 := by
  intro p n hp ⟨j, h1, hj, h⟩
  refine Nat.dvd_of_factorization_pos ?_
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.factorization_choose hp (by omega) (Nat.lt_succ_self _)]
  exact (Finset.card_pos.2 ⟨j, by simp [two_mul] at hj ⊢; omega⟩).ne'
