import OMAStatements.S_oeis_a105802

-- Credit: @agchua

-- c 60 = 11 since a Fibonacci divisor fib j of fib 60 equals fib (gcd j 60); so a 11 is at most 60, not 192.
open OMA.S_oeis_a105802 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a105802.main) := fun H => by
  have := (H.1 5 (by decide)).symm.trans_le (Nat.sInf_le (m := 60) ⟨by decide, ?_⟩)
  · norm_num [Nat.nth_prime_three_eq_seven] at this
  rw [c]
  convert Set.ncard_coe_finset ((Nat.divisors 60).image Nat.fib) using 2
  ext; simp; exact ⟨fun ⟨hd, j, e⟩ => ⟨j.gcd 60, Nat.gcd_dvd_right _ _, by rw [← e, Nat.fib_gcd, Nat.gcd_eq_left (e ▸ hd)]⟩, fun ⟨j, hj, e⟩ => ⟨e ▸ Nat.fib_dvd j 60 hj, j, e⟩⟩
  rfl
