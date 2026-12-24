import OMAReductions.R_Mersenne_new_mersenne_conjecture_R1

/-! The composite-exponent branch of the upstream proof of `Mersenne.new_mersenne_conjecture_of_prime`:
for odd composite `p`, `2 ^ p - 1` is not prime and `(2 ^ q + 1) / 3` is a proper divisor of
`(2 ^ p + 1) / 3` for `q = p.minFac`, so no condition pair can hold. -/

open Mersenne in
theorem OMA.solution : OMA.R_Mersenne_new_mersenne_conjecture_R1.H2 := by
  intro p z3 z1
  suffices ¬Nat.GivesWagstaffPrime p by
    have z12 : ¬(mersenne p).Prime := fun h => z3 h.of_mersenne
    refine ⟨?_, ?_, ?_⟩ <;> grind
  rintro ⟨_, hP⟩
  by_cases hp1 : p = 1
  · grind
  set q := p.minFac
  have z2 : q ∣ p := Nat.minFac_dvd p
  have z5 : q ≠ 2 := fun h =>
    Nat.not_even_iff_odd.mpr z1 (even_iff_two_dvd.mpr (h ▸ z2))
  have z8 : Odd q := (Nat.minFac_prime hp1).odd_of_ne_two z5
  obtain ⟨s, hs⟩ := z2
  have z6 : Odd s := (Nat.odd_mul.mp (hs ▸ z1)).2
  have z0 : 2 ^ q + 1 ∣ 2 ^ p + 1 := by
    grind [one_pow, ← pow_mul, Odd.nat_add_dvd_pow_add_pow (x := 2 ^ q) (y := 1) z6]
  have z7 : 3 ∣ 2 ^ q + 1 := by
    grind [Odd.nat_add_dvd_pow_add_pow (x := 2) (y := 1)]
  have z11 : 3 ∣ 2 ^ p + 1 := z7.trans z0
  obtain ⟨k, hk⟩ := z0
  set d := (2 ^ q + 1) / 3 with hd
  have z4 : d ∣ (2 ^ p + 1) / 3 := by
    use k
    grind [mul_comm, Nat.mul_div_assoc, mul_comm]
  have h8 : 8 ≤ 2 ^ q := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by grind [(Nat.minFac_prime hp1).two_le])
  have z9 : d < (2 ^ p + 1) / 3 := by
    have z10 : 2 ^ q < 2 ^ p := by
      apply Nat.pow_lt_pow_right <;> grind [Nat.not_prime_iff_minFac_lt]
    grind [Nat.mul_div_cancel_left]
  rcases hP.eq_one_or_self_of_dvd d z4 with h | h <;> grind

