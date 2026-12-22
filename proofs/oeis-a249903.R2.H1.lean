import OMAReductions.R_oeis_a249903_R2

open ArithmeticFunction in
theorem OMA.solution : OMA.R_oeis_a249903_R2.H1 := fun n => by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp [Nat.not_prime_zero]
  | one => exact fun _ => ⟨2, 0, Nat.prime_two, rfl⟩
  | prime_pow p k hp _ => exact fun _ => ⟨p, k, hp, rfl⟩
  | coprime a b ha hb hab =>
    have L m (h : 1 < m) : sigma 1 m ≠ 1 := by
      have := Finset.single_le_sum (fun d _ => Nat.zero_le d) (Nat.mem_divisors_self m (by omega))
      rw [sigma_one_apply]
      omega
    rw [isMultiplicative_sigma.map_mul_of_coprime hab]
    exact fun h => absurd h (Nat.not_prime_mul (L a ha) (L b hb))
