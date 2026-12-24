import OMAReductions.R_oeis_a006487_R2

/-! Rational numbers below the square root of two are separated from it by
an inverse-square bound, using the positive integer 2*q^2-p^2. -/

theorem OMA.solution : OMA.R_oeis_a006487_R2.H2 := by
  intro p q hq hl
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hpR : (0 : ℝ) ≤ (p : ℝ) := by positivity
  have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hspos : 0 < Real.sqrt 2 := by positivity
  have hst : Real.sqrt 2 < 2 := by nlinarith
  have hquot : 0 ≤ (p : ℝ) / q := div_nonneg hpR hqR.le
  have hmul : (p : ℝ) < Real.sqrt 2 * q := (div_lt_iff₀ hqR).mp hl
  have hsmall : (p : ℝ)^2 < 2 * (q : ℝ)^2 := by
    calc
      (p : ℝ)^2 < (Real.sqrt 2 * q)^2 := by nlinarith [mul_pos (sub_pos.mpr hmul) (show 0 < Real.sqrt 2 * q + p by positivity)]
      _ = 2 * (q : ℝ)^2 := by rw [mul_pow, hs]
  have hnat : p^2 < 2*q^2 := by exact_mod_cast hsmall
  have hone : (p : ℝ)^2 + 1 ≤ 2 * (q : ℝ)^2 := by exact_mod_cast (show p^2+1 ≤ 2*q^2 by omega)
  have hq2 : (0 : ℝ) < (q : ℝ)^2 := by positivity
  have hd : 0 < Real.sqrt 2 - (p : ℝ) / q := sub_pos.mpr hl
  have hprod : 1 ≤ ((Real.sqrt 2 - (p : ℝ)/q) * (Real.sqrt 2 + (p : ℝ)/q)) * (q : ℝ)^2 := by
    rw [show (Real.sqrt 2 - (p : ℝ)/q) * (Real.sqrt 2 + (p : ℝ)/q) = 2 - ((p : ℝ)/q)^2 by nlinarith]
    field_simp
    nlinarith
  have hupper : Real.sqrt 2 + (p : ℝ)/q ≤ 4 := by linarith
  apply (div_le_iff₀ hd).mpr
  calc
    (1 : ℝ) ≤ (Real.sqrt 2 - (p : ℝ)/q) * (Real.sqrt 2 + (p : ℝ)/q) * (q : ℝ)^2 := hprod
    _ ≤ (Real.sqrt 2 - (p : ℝ)/q) * 4 * (q : ℝ)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hupper hd.le) hq2.le
    _ = 4 * (q : ℝ)^2 * (Real.sqrt 2 - (p : ℝ)/q) := by ring
