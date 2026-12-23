import OMAStatements.S_mo_425608

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_425608.main := by
  intro M E _ _ _ μ H f gradH gradf p σ η hp _ _ hη hH hf hfH A B R hA hB hR
  have hpoint : ∀ x, R x ≤ 4 * η * A x + η⁻¹ * B x := by
    intro x
    dsimp only [R, A, B]
    let a := f x / H x * ‖gradH x‖
    let b := ‖gradf x‖
    have hpower : f x ^ (p - 1) = f x ^ (p - 2) * f x := by
      rw [show p - 1 = p - 2 + 1 by ring,
        Real.rpow_add_of_nonneg (hf x) (sub_nonneg.mpr hp) zero_le_one, Real.rpow_one]
    have ha : a ^ 2 ≤ f x / H x ^ (2 - σ) * ‖gradH x‖ ^ 2 := by
      dsimp [a]
      rw [mul_pow, div_pow, Real.rpow_sub (hH x), Real.rpow_two, div_div_eq_mul_div]
      have h := mul_le_mul_of_nonneg_left (hfH x) (hf x)
      rw [← pow_two] at h
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h (sq_nonneg _))
        (sq_nonneg _)
    have hyoung : 4 * a * b ≤ 4 * η * a ^ 2 + η⁻¹ * b ^ 2 := by
      calc
        _ ≤ 4 * a * b + η⁻¹ * (2 * η * a - b) ^ 2 :=
          le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hη.le) (sq_nonneg _))
        _ = _ := by
          field_simp [hη.ne']
          ring
    calc
      _ ≤ 4 / H x * f x ^ (p - 1) * (‖gradf x‖ * ‖gradH x‖) :=
        mul_le_mul_of_nonneg_left (real_inner_le_norm _ _)
          (mul_nonneg (div_nonneg (by norm_num) (hH x).le) (Real.rpow_nonneg (hf x) _))
      _ = f x ^ (p - 2) * (4 * a * b) := by
        rw [hpower]
        dsimp [a, b]
        ring
      _ ≤ f x ^ (p - 2) * (4 * η * (f x / H x ^ (2 - σ) * ‖gradH x‖ ^ 2) +
          η⁻¹ * b ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (hf x) _)
        exact hyoung.trans (add_le_add_left
          (mul_le_mul_of_nonneg_left ha (by positivity)) _)
      _ = _ := by
        rw [hpower]
        dsimp [b]
        ring
  have hA' := hA.const_mul (4 * η)
  have hB' := hB.const_mul η⁻¹
  calc
    _ ≤ ∫ x, (4 * η * A x + η⁻¹ * B x) ∂μ :=
      integral_mono hR (hA'.add hB') hpoint
    _ = _ := by rw [integral_add hA' hB', integral_const_mul, integral_const_mul]
