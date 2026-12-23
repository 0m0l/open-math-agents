import OMAReductions.R_oeis_a205510_R3
import Mathlib

open OMA.S_oeis_a205510

theorem OMA.solution : OMA.R_oeis_a205510_R3.H2 := by
  intro p k h
  have he : Even (p / 2 ^ k) := Nat.even_iff.mpr h
  have hd : (p ^^^ (p + 2 ^ k)) / 2 ^ k = 1 := by
    rw [Nat.xor_div_two_pow, Nat.add_div_right _ (Nat.two_pow_pos k),
        ← Nat.xor_one_of_even he, Nat.xor_xor_cancel_left]
  have hm : (p ^^^ (p + 2 ^ k)) % 2 ^ k = 0 := by
    rw [Nat.xor_mod_two_pow, Nat.add_mod_right, Nat.xor_self]
  have hx := Nat.mod_add_div (p ^^^ (p + 2 ^ k)) (2 ^ k)
  rw [hm, hd, zero_add] at hx
  unfold binaryHammingDistance
  rw [← hx, Nat.digits_base_pow_mul (by decide) (by decide)]
  simp
