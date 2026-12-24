import OMAReductions.R_oeis_a109799_R1

open ArithmeticFunction in
theorem OMA.solution : OMA.R_oeis_a109799_R1.H1 := fun p hp hp3 => by
  obtain ⟨k, rfl⟩ := hp.odd_of_ne_two (by omega)
  have : 4 ^ k % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  have : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by rw [pow_succ, pow_mul]; ring
  have := Nat.le_self_pow (by omega : k ≠ 0) 4
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ (2 * k + 1) - 1 + 2 = 3 * m := ⟨(2 * 4 ^ k + 1) / 3, by omega⟩
  rw [OMA.S_oeis_a109799.IsChenPrime, hm, show (2 ^ (2 * k + 1) + 1) / 3 = m by omega, ← cardFactors_apply,
    cardFactors_mul (by norm_num) (by omega), cardFactors_apply_prime Nat.prime_three]
  simp [Nat.prime_mul_iff, show m ≠ 1 by omega]
  exact fun _ => by rw [← cardFactors_eq_one_iff_prime]; omega
