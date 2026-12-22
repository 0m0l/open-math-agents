import OMAStatements.S_oeis_a176006

open PowerSeries OMA.S_oeis_a176006

theorem OMA.solution : type_of% @OMA.S_oeis_a176006.main := by
  have sub : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have sq : S ^ 2 = R := by
    rw [S, ← subst_pow sub, pow_two, ← binomialSeries_add,
      show (1/2 : ℚ) + 1/2 = (1 : ℕ) by norm_num, binomialSeries_nat,
      pow_one, subst_add sub, subst_X sub, ← coe_substAlgHom sub, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (3 - X - S) * (2 - 2 * X)⁻¹ with defA
  have root : S = 3 - X - A * (2 - 2 * X) := by
    rw [defA, mul_assoc, PowerSeries.inv_mul_cancel]
    · ring
    · simp [map_ofNat]
  let D := d⁄dX ℚ
  have h : 2 * S^2 * D S = D (S^2) * S := by simp [D]; ring
  rw [sq, root] at h
  have series : -C 4 * D A + C 28 * D A * X - C 28 * D A * X^2 + C 4 * D A * X^3 -
      C 8 * A - C 8 * A * X = -C 16 := by
    simp [D, R, ← map_ofNat C] at h
    simp [map_ofNat] at h
    simp [D, map_ofNat]
    linear_combination h
  have c := congrArg (coeff (k+2)) series
  rcases k with _ | k <;> simp [D, coeff_mul_X_pow', coeff_derivative] at c ⊢ <;> linear_combination -1/4 * c
