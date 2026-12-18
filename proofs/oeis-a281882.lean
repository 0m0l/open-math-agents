import OMAStatements.S_oeis_a281882

/-!
# A281882: the only primes in the sequence are 2 and 3

Write p + 1 = 2^e * o with o odd, so the number of divisors is (e + 1) * d(o). If it is prime,
either e = 0 (p even, so p = 2) or o = 1, and then p = 2^e - 1 forces e prime (Mersenne);
e and e + 1 both prime gives e = 2 and p = 3.
-/

open OMA.S_oeis_a281882

theorem OMA.solution : type_of% @OMA.S_oeis_a281882.main := fun p hp => by
  rw [IsTerm, ArithmeticFunction.sigma_one_apply, hp.sum_divisors]
  refine ⟨fun h => ?_, by rintro (rfl | rfl) <;> decide⟩
  obtain ⟨e, o, ho, hm⟩ := Nat.exists_eq_two_pow_mul_odd p.add_one_ne_zero
  simp [hm, (ho.coprime_two_left.pow_left e).card_divisors_mul, Nat.divisors_prime_pow Nat.prime_two, Nat.prime_mul_iff] at h
  have := hp.two_le
  have := hp.eq_two_or_odd
  rcases h with ⟨h, rfl⟩ | ⟨-, rfl⟩
  · have he := (Nat.prime_of_pow_sub_one_prime (n := e) (by rintro rfl; omega) (by rwa [show 2^e - 1 = p by omega])).2
    have := he.two_le; have := h.eq_two_or_odd; rcases he.eq_two_or_odd with rfl | _ <;> omega
  · cases ho; omega
