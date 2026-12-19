import OMAStatements.S_oeis_a009191

theorem OMA.solution : type_of% @OMA.S_oeis_a009191.main := by
  intro k hk
  obtain ⟨p, h, hp⟩ := Nat.exists_infinite_primes (k + 1)
  have c := Nat.coprime_of_lt_prime (by omega) (by omega : k < p) hp
  have d := Nat.coprime_of_lt_prime (Finset.card_pos.2 (Nat.nonempty_divisors.2 (by omega))).ne'
    ((Nat.card_divisors_le_self k).trans_lt (by omega)) hp
  exact ⟨k * p ^ (k - 1), by rw [OMA.S_oeis_a009191.a, (c.pow_left _).symm.card_divisors_mul,
    Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range, Nat.sub_add_cancel hk, mul_comm _ k, Nat.gcd_mul_left,
    (d.pow_left _).gcd_eq_one, mul_one]⟩
