import OMAStatements.S_oeis_a008287

-- First proof: @caa1982 (#27719), who also formalized the statement (#9526).
open Polynomial Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a008287.main := by
  intro n k _
  have h : (1 + X + X^2 + X^3 : ℤ[X]) =
      X * (C (-2) * (1+X)) + (1+X)^3 := by simp; ring
  rw [OMA.S_oeis_a008287.T, h, add_pow, finsetSum_coeff]
  simp_rw [mul_pow, ← C_pow, mul_assoc, coeff_X_pow_mul']
  apply sum_congr_of_eq_on_inter
  · intro j _ hj
    exact if_neg (by simpa using hj)
  · intro j _ hj
    simp [Nat.choose_eq_zero_of_lt (by simpa using hj : n<j)]
  · intro j hj hk
    rw [if_pos (mem_range_succ_iff.mp hk), coeff_C_mul, ← mul_assoc, ← pow_mul,
      ← pow_add, ← C_eq_natCast, coeff_mul_C, coeff_one_add_X_pow,
      show j + 3*(n-j) = 3*n-2*j by have := mem_range.mp hj; omega]
    ring
