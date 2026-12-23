import OMAStatements.S_oeis_a266516

open OMA.S_oeis_a266516

theorem OMA.solution : type_of% @OMA.S_oeis_a266516.main := by
  have S n : ∀ x, state 29 n x = if Even n then x = 0 else x ≠ -1 := by
    induction n <;> simp [state, step, *] <;> grind
  have T n (i : ℕ) : ((state 29 n (n - i)).toNat : ℚ) =
      if Even n then if i = n then 1 else 0 else 1 - if i = n + 1 then 1 else 0 := by
    simp [Bool.toNat, cond_eq_ite, *]; grind
  norm_num +contextual [a, rowValue, sub_mul, geom_sum_eq, pow_add, pow_mul, *]; grind
