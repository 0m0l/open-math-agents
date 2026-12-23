import OMAStatements.S_oeis_a265035
import Mathlib

/-!
# A265035: the closed form follows from the generating function

Following the merged proof: let `f` be `1, 3, 6, 9, 11` for `n < 5` and `3 n - A010892 (n + 1)`
after. Comparing coefficients shows `(∑ f n x^n) * D = N`, so `f` is the coefficient sequence of
`N / D`; the tail uses that the period-6 sequence `A010892` is annihilated by
`D = (1 - x)² (1 - x + x²)`.
-/

open PowerSeries OMA.S_oeis_a265035 in
theorem OMA.solution : type_of% @OMA.S_oeis_a265035.main := by
  intro n hn
  have hA (m : ℕ) : (A010892 (m + 4) : ℚ) - 3 * A010892 (m + 3) + 4 * A010892 (m + 2) -
      3 * A010892 (m + 1) + A010892 m = 0 := by
    have := Nat.mod_lt m (by norm_num : 6 > 0)
    interval_cases h : m % 6 <;> simp (disch := omega) only [A010892, if_pos, if_neg] <;> norm_num
  have key : mk (fun n => [1, 3, 6, 9, 11].getD n (3 * n - A010892 (n + 1) : ℚ)) *
      (1 - 3 * X + 4 * X ^ 2 - 3 * X ^ 3 + X ^ 4) = 1 + X ^ 2 + 2 * X ^ 5 - 2 * X ^ 6 + 2 * X ^ 7 - X ^ 8 := by
    ext (_|_|_|_|_|_|_|_|_|k) <;> simp [mul_add, mul_sub, ← mul_assoc, ← map_ofNat C, coeff_mul_C, coeff_mul_X_pow',
      coeff_X_pow] <;> first | linear_combination -hA (k + 6) | norm_num [A010892]
  rw [a, ← key, mul_assoc, PowerSeries.mul_inv_cancel _ (by simp), mul_one, coeff_mk,
    List.getD_eq_default _ _ (by simpa)]
