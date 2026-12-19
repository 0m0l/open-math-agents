import OMAStatements.S_oeis_a176675

open PowerSeries OMA.S_oeis_a176675

theorem l : ∀ n, aList n = (List.range (n + 1)).map a
  | 0 | 1 => rfl
  | n + 2 => by
    rw [List.range_succ]
    simp [a, aList, l (n + 1)]

theorem OMA.solution : type_of% @OMA.S_oeis_a176675.main :=
  fun
  | m + 3, _ => by
    -- The defining convolution gives a quadratic equation for the series.
    have h : mk a = 1 + X * (mk a * mk a - mk 1) := by
      ext (_ | _ | n)
      · simp [a, aList]
      · simp [a, aList, coeff_succ_X_mul]
      · simp [coeff_succ_X_mul]
        simp [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        rw [a, aList, l]
        simp
        exact Finset.sum_congr rfl (by grind)
    -- Complete the square, then eliminate the square by differentiation.
    have c i : coeff (i + 1) (2 • (X * mk a) - 1) = 2 • a i := by simp [-nsmul_eq_mul, coeff_one]
    have q : (1 - X : ℤ⟦X⟧) * (2 • (X * mk a) - 1) ^ 2 = 1 - 5 • X + 8 • X ^ 2 := by
      linear_combination 4 * X * X * mk_one_mul_one_sub_eq_one ℤ - 4 * X * (1 - X) * h
    generalize 2 • (X * mk a) - 1 = U at c q
    have d := congr(derivative ℤ $q)
    simp [-nsmul_eq_mul] at d
    have e := congr(coeff (m + 3) $(show 2 • derivative ℤ U + 4 • U = X * (12 • derivative ℤ U + 16 • U - X * (26 • derivative ℤ U + 8 • U - X * 16 • derivative ℤ U)) by
      linear_combination (U - 2 * (1 - X) * derivative ℤ U) * q + U * (1 - X) * d))
    simp [coeff_derivative, c, -nsmul_eq_mul] at e ⊢
    linarith

