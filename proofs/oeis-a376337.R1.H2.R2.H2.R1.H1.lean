import OMAReductions.R_oeis_a376337_R1_H2_R2_H2_R1

private theorem no_root_mod_five (x : ZMod 5) :
    x * (x - 1) + 2 ≠ 0 := by
  fin_cases x <;> decide

theorem OMA.solution : OMA.R_oeis_a376337_R1_H2_R2_H2_R1.H1 := by
  intro p q hp _ hq square _ resultant equality
  norm_num at resultant
  have q11 : q ∣ 11 := by exact_mod_cast resultant
  have eq11 := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp q11
  subst q
  have factor : 11 ∣ 2 * p ^ 2 + 1 :=
    (by decide : 11 ∣ 11^2).trans square
  have ten := Nat.totient_dvd_of_dvd factor
  rw [Nat.totient_prime (by decide : Nat.Prime 11)] at ten
  have five : 5 ∣ p * (p-1) + 2 := by
    simp only [Nat.reduceSub, pow_one] at equality
    rw [equality]
    exact (by decide : 5 ∣ 11-1).trans (ten.trans (dvd_mul_left _ _))
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr five
  push_cast [Nat.cast_sub hp.one_le] at zero
  exact no_root_mod_five (p : ZMod 5) zero
