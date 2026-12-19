import OMAStatements.S_oeis_a110322

-- Credit: @vavo. Uses Martin Clever's inhomogeneous recurrence recorded in A110322.

open OMA.S_oeis_a110322 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a110322.main := by
  let G : PowerSeries ℚ := (1 * W + 0) * (1 - X - 2 * X ^ 2)⁻¹
  have hW : W = exp ℚ := X_subst _
  have hG : (1 - X - 2 * X ^ 2 : PowerSeries ℚ) * G = exp ℚ := by
    simp only [G, one_mul, add_zero, hW]
    rw [mul_left_comm, PowerSeries.mul_inv_cancel _ (by simp), mul_one]
  have hx (k : ℕ) : coeff (k + 1) (X * G) = coeff k G := by
    simpa only [pow_one] using coeff_X_pow_mul G 1 k
  have recurrence (k : ℕ) :
      a (k + 2) - (k + 2 : ℚ) * a (k + 1) - 2 * (k + 2 : ℚ) * (k + 1) * a k = 1 := by
    have h := congrArg (coeff (k + 2)) hG
    rw [sub_mul, sub_mul, one_mul, mul_assoc, ← map_ofNat (C (R := ℚ)) 2,
      map_sub, map_sub, coeff_C_mul, hx, coeff_X_pow_mul, coeff_exp,
      Algebra.algebraMap_self, RingHom.id_apply] at h
    have e := (eq_div_iff (by positivity : ((k + 2).factorial : ℚ) ≠ 0)).mp h
    unfold a
    change ((k + 2).factorial : ℚ) * coeff (k + 2) G -
      (k + 2 : ℚ) * (((k + 1).factorial : ℚ) * coeff (k + 1) G) -
        2 * (k + 2 : ℚ) * (k + 1) * ((k.factorial : ℚ) * coeff k G) = 1
    simp only [Nat.factorial_succ, Nat.cast_mul] at e ⊢
    push_cast at e ⊢
    linear_combination e
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  simp only [Nat.reduceSubDiff, Nat.add_sub_cancel]
  have h := recurrence (k + 1)
  push_cast at h ⊢
  linear_combination h - recurrence k
