import OMAReductions.R_Erdos647_erdos_647_R2

open ArithmeticFunction

open ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_Erdos647_erdos_647_R2.H2 := by
  intro t k ht hk hp
  have hk' : (∃ c, 720720 = k * c ∧ 30030 ≤ c) ∧ 0 < k ∧ k ≤ 24 ∧
      2 * sigma 0 k ≤ k + 2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    refine ⟨⟨720720 / k, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  obtain ⟨⟨c, hc, hc30⟩, hkpos, hk24, hsig⟩ := hk'
  rw [show 720720 / k = c by rw [hc, Nat.mul_div_cancel_left _ hkpos]] at hp
  have hpk : k < c * t - 1 := by have := hc30.trans (Nat.le_mul_of_pos_right c ht); omega
  have heq : 720720 * t - k = k * (c * t - 1) := by
    rw [Nat.mul_sub, mul_one, hc, mul_assoc]
  have hcop : Nat.Coprime k (c * t - 1) := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    exact fun h => absurd (Nat.le_of_dvd hkpos h) (by omega)
  rw [heq, isMultiplicative_sigma.map_mul_of_coprime hcop, mul_comm,
    show sigma 0 (c * t - 1) = 2 by simpa using sigma_zero_apply_prime_pow hp (i := 1)]
  exact hsig
