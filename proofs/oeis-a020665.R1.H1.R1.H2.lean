import OMAReductions.R_oeis_a020665_R1_H1_R1
import Mathlib

-- Credit: @pankajarm
-- https://oeis.org/A020665, statement by @bear20252026, parent by @Value-DD (#126231).

theorem OMA.solution : OMA.R_oeis_a020665_R1_H1_R1.H2 := by
  intro n d t h k j hj
  have ht : n^t ≡ 1 [MOD 10^d] := by
    unfold Nat.ModEq
    conv_rhs => rw [← h, Nat.mod_mod]
  have eq := ht.pow (k / t)
  rw [one_pow] at eq
  have e := eq.mul_left (n ^ (k % t))
  rw [mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] at e
  exact e.of_dvd (pow_dvd_pow 10 hj)
