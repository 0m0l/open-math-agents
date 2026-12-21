import OMAStatements.S_oeis_a380281

/-
Write halfRising j and oddProduct j with factorials, expand (1 + x^2)^n by the binomial theorem and
integrate term by term: both sides become sums of the same terms. With n = k + d, each term is a
factorial identity, closed by field_simp and ring.
-/

open OMA.S_oeis_a380281 Finset Nat in
theorem OMA.solution : type_of% @OMA.S_oeis_a380281.main := by
  have h (j) : (oddProduct j : ℝ) = 2 ^ j * halfRising j := by
    induction j <;> simp_all [oddProduct, halfRising, prod_range_succ]; ring
  have g (j) : halfRising j = (2 * j)! / 4 ^ j / j ! := by
    induction j <;> simp_all [halfRising, prod_range_succ, mul_add, factorial_succ]; field_simp; ring
  intro n
  simp_rw [add_comm (1:ℝ), add_pow]
  rw [intervalIntegral.integral_finsetSum fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨d, rfl⟩ := exists_add_of_le (mem_range_succ_iff.1 hk)
  simp [entry, h, g, cast_choose, mul_add, factorial_succ, integral_pow, ← pow_mul]
  field_simp
  ring
