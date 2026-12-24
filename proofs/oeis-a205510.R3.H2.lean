import OMAReductions.R_oeis_a205510_R3

open OMA.S_oeis_a205510

theorem OMA.solution : OMA.R_oeis_a205510_R3.H2 := by
  intro p k h
  have e := Nat.mod_add_div (p ^^^ (p + 2 ^ k)) (2 ^ k)
  rw [Nat.xor_mod_two_pow, Nat.add_mod_right, Nat.xor_self, Nat.xor_div_two_pow,
    Nat.add_div_right _ (Nat.two_pow_pos k), ← Nat.xor_one_of_even (Nat.even_iff.mpr h),
    Nat.xor_xor_cancel_left, Nat.mul_one, Nat.zero_add] at e
  rw [binaryHammingDistance, ← e, ← mul_one (2 ^ k),
    Nat.digits_base_pow_mul (by decide) (by decide)]
  simp
