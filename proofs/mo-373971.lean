import OMAStatements.S_mo_373971

open OMA.S_mo_373971

private def rowM (a : ℝ) : Matrix (Fin 1) (Fin 2) ℝ := fun _ => ![a,0]

private def scalarM (a : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => a

private theorem gram (a : ℝ) : rowM a * (rowM a).transpose = scalarM (a^2) := by
  ext i j
  simp [scalarM, rowM, Matrix.mul_apply, Fin.sum_univ_two, pow_two]

private theorem pinv_row (a : ℝ) (ha : a ≠ 0) : pinv (rowM a) = (rowM a⁻¹).transpose := by
  rw [pinv, Matrix.inv_eq_right_inv (B := scalarM ((a^2)⁻¹))]
  · ext i j
    fin_cases i <;> simp [scalarM, rowM, Matrix.mul_apply, pow_two, ha]
  rw [gram]
  ext i j
  simp [Matrix.mul_apply, scalarM, ha, Matrix.one_apply, Subsingleton.elim i j]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373971.main) := by
  intro h
  obtain ⟨C, hb⟩ := h 1 2 (by decide) 1 zero_lt_one
  obtain ⟨t, ht, htC⟩ : ∃ t : ℝ, 1 < t ∧ C < t - 1 := ⟨|C| + 2, by linarith [abs_nonneg C], by linarith [le_abs_self C]⟩
  have h0 : t⁻¹ ≠ 0 := inv_ne_zero (by linarith : 0 < t).ne'
  have hd (a : ℝ) (ha : a ≠ 0) : (rowM a * (rowM a).transpose).det ≠ 0 := by rw [gram, Matrix.det_fin_one]; exact pow_ne_zero _ ha
  have bad := hb (rowM 1) (rowM t⁻¹) (hd 1 one_ne_zero) (hd _ h0) (by
    simp [frob, rowM, Real.sqrt_sq_eq_abs, abs_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ ht.le))]
    <;> positivity)
  rw [pinv_row 1 one_ne_zero, pinv_row _ h0] at bad
  simp [frob, rowM, Real.sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.mpr ht.le)] at bad
  linarith
