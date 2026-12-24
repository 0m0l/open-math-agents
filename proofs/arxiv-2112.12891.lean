import OMAStatements.S_arxiv_2112_12891

open PowerSeries

private theorem coeff_inv_power (k e : ℕ) :
    coeff e (((1 - X : ℚ⟦X⟧)⁻¹) ^ (k + 1)) =
      ((k + e).factorial : ℚ) / ((k.factorial : ℚ) * (e.factorial : ℚ)) := by
  have h : (1 - X : ℚ⟦X⟧)⁻¹ = (mk 1 : ℚ⟦X⟧) :=
    (inv_eq_iff_mul_eq_one (by simp)).2 (mk_one_mul_one_sub_eq_one ℚ)
  rw [h, mk_one_pow_eq_mk_choose_add, coeff_mk, Nat.cast_add_choose]

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_12891.main := by
  have factorial_ne_zero (n : ℕ) : (n.factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
  constructor
  · apply PowerSeries.ext
    intro d
    simp only [coeff_mk]
    apply PowerSeries.ext
    intro e
    simp only [coeff_smul, coeff_mk, coeff_inv_power, smul_eq_mul]
    field_simp [factorial_ne_zero]
  · apply PowerSeries.ext
    intro d
    simp only [coeff_mk]
    apply PowerSeries.ext
    intro e
    simp only [coeff_smul, coeff_mk, coeff_inv_power, smul_eq_mul]
    field_simp [factorial_ne_zero]
