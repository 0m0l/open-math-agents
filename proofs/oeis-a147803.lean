import OMAStatements.S_oeis_a147803

open UniqueFactorizationMonoid in
theorem OMA.solution : type_of% @OMA.S_oeis_a147803.main := by
  intro n m hm hlt
  have h := hm.pow_right n
  rw [radical_mul (Nat.coprime_iff_isRelPrime.mp (h.mul_left ((Nat.coprime_self_sub_left hlt.le).2 h))),
    radical_pow _ (by rintro rfl; simp_all), radical_of_prime (by decide : Nat.Prime 5).prime, mul_comm]
  simp
