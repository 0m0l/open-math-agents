import OMAStatements.S_oeis_a098216

open OMA.S_oeis_a098216 in
theorem OMA.solution : type_of% @OMA.S_oeis_a098216.main := by
  intro goldbachH k hk rep
  obtain ⟨j, hj⟩ := hk
  constructor
  · constructor
    · rintro ⟨p, q, hp, hq, hsum⟩
      have := hp.two_le
      have := hq.two_le
      omega
    · intro h
      exact goldbachH _ (by omega) ⟨j + 1, by omega⟩
  · intro p q hp hq hsum hne
    have value : p * q - (p * q).totient = k := by
      rw [Nat.totient_mul ((Nat.coprime_primes hp hq).2 hne), Nat.totient_prime hp,
        Nat.totient_prime hq]
      apply Nat.sub_eq_of_eq_add
      have h := Nat.sub_add_cancel hp.one_le
      have h' := Nat.sub_add_cancel hq.one_le
      nlinarith [congrArg₂ (· * ·) h h']
    exact ⟨value, Nat.mul_pos hp.pos hq.pos, Nat.not_prime_mul hp.ne_one hq.ne_one, value ▸ rep⟩
