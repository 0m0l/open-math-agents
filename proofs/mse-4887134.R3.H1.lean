import OMAReductions.R_mse_4887134_R3

-- Credit: @bigdegenenergy for the obstruction modulo 25.
private theorem two_order_mod_25 : orderOf (2 : ZMod 25) = 20 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide)
  intro p hp hd
  have hfac : p ∣ 2 ^ 2 * 5 := by simpa using hd
  rcases hp.dvd_mul.mp hfac with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hp Nat.prime_two h
    subst p
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h
    subst p
    decide

theorem OMA.solution : OMA.R_mse_4887134_R3.H1 := by
  intro k _ hk
  have hperiod : (2 : ZMod 25) ^ 20 = 1 := by decide
  have hpow : (2 : ZMod 25) ^ k = (2 : ZMod 25) ^ 3 := by
    calc
      (2 : ZMod 25) ^ k = (2 : ZMod 25) ^ (k % 20 + 20 * (k / 20)) := by
        rw [Nat.mod_add_div]
      _ = (2 : ZMod 25) ^ 3 := by
        rw [pow_add, pow_mul, hperiod, one_pow, mul_one, hk]
  constructor
  · apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [hpow]
    decide
  · intro h
    have hunit : (2 : ZMod 25) ^ (3 * 2 ^ k) = 1 := by
      simpa using (ZMod.natCast_eq_natCast_iff _ _ 25).mpr h
    have hdiv := orderOf_dvd_iff_pow_eq_one.mpr hunit
    rw [two_order_mod_25] at hdiv
    have hfive : 5 ∣ 3 * 2 ^ k := dvd_trans (by decide : 5 ∣ 20) hdiv
    rcases (show Nat.Prime 5 by decide).dvd_mul.mp hfive with hthree | htwo
    · exact (by decide : ¬ 5 ∣ 3) hthree
    · exact (by decide : ¬ 5 ∣ 2) ((show Nat.Prime 5 by decide).dvd_of_dvd_pow htwo)
