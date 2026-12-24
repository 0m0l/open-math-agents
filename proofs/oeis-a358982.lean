import OMAStatements.S_oeis_a358982

-- x = 10^N * 587 for every N: x^3 = 10^(3N) * 202262003, and trailing zeros do not change digit sums
-- (Nat.digits_base_pow_mul), so the sums are 17 < 20.
open OMA.S_oeis_a358982 in
theorem OMA.solution : type_of% @OMA.S_oeis_a358982.main := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  have h : n < 10^n := Nat.lt_pow_self (by decide)
  refine ⟨10^n * 587, ?_, by omega⟩
  change digitSum _ < digitSum _
  rw [digitSum,digitSum,mul_pow,←pow_mul]
  repeat rw [Nat.digits_base_pow_mul (by decide) (by decide)]
  norm_num
