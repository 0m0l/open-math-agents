import OMAReductions.R_mo_498924_R1

-- Credit @bigdegenenergy for the cube-denominator reduction.
theorem OMA.solution : OMA.R_mo_498924_R1.H1 := by
  intro x z hz
  let a : ℝ := Real.sqrt 2
  let b : ℝ := (x : ℝ) / (z : ℝ) ^ 2
  have hz₁ : (1 : ℝ) ≤ (z : ℝ) := by
    exact_mod_cast (show (1 : ℤ) ≤ z by omega)
  have hz₀ : 0 < (z : ℝ) := by linarith
  have hd : 0 < (z : ℝ) ^ 4 := pow_pos hz₀ _
  have ha₀ : 0 ≤ a := Real.sqrt_nonneg _
  have ha₂ : a ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ha₁ : 1 ≤ a := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ 1 + a by positivity)]
  have hc : a ^ 3 = 2 * a := by linear_combination a * ha₂
  have hbc : b ^ 3 = (x : ℝ) ^ 3 / ((z : ℝ) ^ 3) ^ 2 := by
    dsimp [b]
    rw [div_pow, ← pow_mul, ← pow_mul]
  change (1 / 2 : ℝ) / (z : ℝ) ^ 4 ≤ |2 * a - (x : ℝ) ^ 3 / ((z : ℝ) ^ 3) ^ 2|
  rw [← hc, ← hbc]
  by_cases hb : 0 ≤ b
  · have hab : a ≠ b := by
      simpa only [a, b, Rat.cast_div, Rat.cast_pow, Rat.cast_intCast] using
        irrational_sqrt_two.ne_rat ((x : ℚ) / (z : ℚ) ^ (2 : ℕ))
    have hsum : 0 < a + b := by linarith
    have hsq : a ^ 2 - b ^ 2 = ((2 * z ^ 4 - x ^ 2 : ℤ) : ℝ) / (z : ℝ) ^ 4 := by
      push_cast
      rw [ha₂]
      dsimp [b]
      field_simp
      <;> ring
    have hi : (2 * z ^ 4 - x ^ 2 : ℤ) ≠ 0 := by
      intro h
      rw [h, Int.cast_zero, zero_div] at hsq
      have hm : (a - b) * (a + b) = 0 := by linear_combination hsq
      exact (mul_ne_zero (sub_ne_zero.mpr hab) hsum.ne') hm
    have hint : (1 : ℤ) ≤ |2 * z ^ 4 - x ^ 2| := by
      have := abs_pos.mpr hi
      omega
    have hreal : (1 : ℝ) ≤ |((2 * z ^ 4 - x ^ 2 : ℤ) : ℝ)| := by exact_mod_cast hint
    have hgap : 1 / (z : ℝ) ^ 4 ≤ |a ^ 2 - b ^ 2| := by
      rw [hsq, abs_div, abs_of_pos hd]
      exact div_le_div_of_nonneg_right hreal hd.le
    have hfactor : a + b ≤ a ^ 2 + a * b + b ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ha₁) (show 0 ≤ a + b by linarith), sq_nonneg b]
    have hcomp : |a ^ 2 - b ^ 2| ≤ |a ^ 3 - b ^ 3| := calc
      |a ^ 2 - b ^ 2| = |a - b| * (a + b) := by
        rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul, abs_of_pos hsum]
      _ ≤ |a - b| * (a ^ 2 + a * b + b ^ 2) := mul_le_mul_of_nonneg_left hfactor (abs_nonneg _)
      _ = |a ^ 3 - b ^ 3| := by
        rw [show a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) by ring,
          abs_mul, abs_of_nonneg (hsum.le.trans hfactor)]
    exact (div_le_div_of_nonneg_right (by norm_num : (1 / 2 : ℝ) ≤ 1) hd.le).trans (hgap.trans hcomp)
  · have hbn : b ^ 3 ≤ 0 := by
      have h' : b ≤ 0 := (lt_of_not_ge hb).le
      simpa only [pow_succ, pow_one] using mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) h'
    have hz4 : (1 : ℝ) ≤ (z : ℝ) ^ 4 := one_le_pow₀ hz₁
    have ht : (1 / 2 : ℝ) / (z : ℝ) ^ 4 ≤ 1 := (div_le_iff₀ hd).2 (by linarith)
    exact ht.trans ((show (1 : ℝ) ≤ a ^ 3 - b ^ 3 by linarith).trans (le_abs_self _))
