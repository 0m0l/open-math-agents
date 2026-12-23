import OMAStatements.S_mo_452651
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_452651.main := by
  intro P hP a ha
  by_contra hcon
  push Not at hcon
  choose c hc using hcon
  have gen : ∀ (v b : Fin 3 → ℝ), 0 < v ⬝ᵥ v →
      1 / Real.sqrt 2 < |(Real.sqrt (v ⬝ᵥ v))⁻¹ • v ⬝ᵥ b| → v ⬝ᵥ v < 2 * (v ⬝ᵥ b) ^ 2 := by
    intro v b hv h
    rw [smul_dotProduct, smul_eq_mul, abs_mul, abs_inv, abs_of_pos (Real.sqrt_pos.mpr hv)] at h
    have h0 : (0 : ℝ) ≤ 1 / Real.sqrt 2 := by positivity
    have h3 := pow_lt_pow_left₀ h h0 two_ne_zero
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num), mul_pow, inv_pow, Real.sq_sqrt hv.le,
      sq_abs, inv_mul_eq_div, lt_div_iff₀ hv] at h3
    linarith
  have key : ∀ i, P i ⬝ᵥ P i < 2 * (P i ⬝ᵥ a (c i)) ^ 2 := by
    intro i
    refine gen (P i) (a (c i)) ?_ (hc i)
    fin_cases i <;> simp [hP, dotProduct, Fin.sum_univ_three] <;> norm_num
  have e0_1 : (c 0).val ≠ (c 1).val := by
    intro h
    have h1 := key 0
    have h2 := key 1
    rw [← Fin.ext h] at h2
    have hu := ha (c 0)
    simp only [hP, dotProduct, Fin.sum_univ_three, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h1 h2 hu
    nlinarith [sq_nonneg ((0 : ℝ) * a (c 0) 0 + (0 : ℝ) * a (c 0) 1 + (1 : ℝ) * a (c 0) 2)]
  have e0_2 : (c 0).val ≠ (c 2).val := by
    intro h
    have h1 := key 0
    have h2 := key 2
    rw [← Fin.ext h] at h2
    have hu := ha (c 0)
    simp only [hP, dotProduct, Fin.sum_univ_three, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h1 h2 hu
    nlinarith [sq_nonneg ((0 : ℝ) * a (c 0) 0 + (-1 : ℝ) * a (c 0) 1 + (0 : ℝ) * a (c 0) 2)]
  have e0_3 : (c 0).val ≠ (c 3).val := by
    intro h
    have h1 := key 0
    have h2 := key 3
    rw [← Fin.ext h] at h2
    have hu := ha (c 0)
    simp only [hP, dotProduct, Fin.sum_univ_three, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h1 h2 hu
    nlinarith [sq_nonneg ((0 : ℝ) * a (c 0) 0 + (-1 : ℝ) * a (c 0) 1 + (1 : ℝ) * a (c 0) 2)]
  have e0_4 : (c 0).val ≠ (c 4).val := by
    intro h
    have h1 := key 0
    have h2 := key 4
    rw [← Fin.ext h] at h2
    have hu := ha (c 0)
    simp only [hP, dotProduct, Fin.sum_univ_three, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h1 h2 hu
    nlinarith [sq_nonneg ((0 : ℝ) * a (c 0) 0 + (-1 : ℝ) * a (c 0) 1 + (-1 : ℝ) * a (c 0) 2)]
  have e1_2 : (c 1).val ≠ (c 2).val := by
    intro h
    have h1 := key 1
    have h2 := key 2
    rw [← Fin.ext h] at h2
    have hu := ha (c 1)
    simp only [hP, dotProduct, Fin.sum_univ_three, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h1 h2 hu
    nlinarith [sq_nonneg ((1 : ℝ) * a (c 1) 0 + (0 : ℝ) * a (c 1) 1 + (0 : ℝ) * a (c 1) 2)]
  have e1_5 : (c 1).val ≠ (c 5).val := by
    intro h
    have h1 := key 1
    have h2 := key 5
    rw [← Fin.ext h] at h2
    have hu := ha (c 1)
    simp only [hP, dotProduct, Fin.sum_univ_three, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h1 h2 hu
    nlinarith [sq_nonneg ((1 : ℝ) * a (c 1) 0 + (0 : ℝ) * a (c 1) 1 + (-1 : ℝ) * a (c 1) 2)]
  have e1_6 : (c 1).val ≠ (c 6).val := by
    intro h
    have h1 := key 1
    have h2 := key 6
    rw [← Fin.ext h] at h2
    have hu := ha (c 1)
    simp only [hP, dotProduct, Fin.sum_univ_three, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h1 h2 hu
    nlinarith [sq_nonneg ((1 : ℝ) * a (c 1) 0 + (0 : ℝ) * a (c 1) 1 + (1 : ℝ) * a (c 1) 2)]
  have e2_7 : (c 2).val ≠ (c 7).val := by
    intro h
    have h1 := key 2
    have h2 := key 7
    rw [← Fin.ext h] at h2
    have hu := ha (c 2)
    simp only [hP, dotProduct, Fin.sum_univ_three, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h1 h2 hu
    nlinarith [sq_nonneg ((-1 : ℝ) * a (c 2) 0 + (1 : ℝ) * a (c 2) 1 + (0 : ℝ) * a (c 2) 2)]
  have e2_8 : (c 2).val ≠ (c 8).val := by
    intro h
    have h1 := key 2
    have h2 := key 8
    rw [← Fin.ext h] at h2
    have hu := ha (c 2)
    simp only [hP, dotProduct, Fin.sum_univ_three, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h1 h2 hu
    nlinarith [sq_nonneg ((-1 : ℝ) * a (c 2) 0 + (-1 : ℝ) * a (c 2) 1 + (0 : ℝ) * a (c 2) 2)]
  have e3_4 : (c 3).val ≠ (c 4).val := by
    intro h
    have h1 := key 3
    have h2 := key 4
    rw [← Fin.ext h] at h2
    have hu := ha (c 3)
    simp only [hP, dotProduct, Fin.sum_univ_three, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h1 h2 hu
    nlinarith [sq_nonneg ((2 : ℝ) * a (c 3) 0 + (0 : ℝ) * a (c 3) 1 + (0 : ℝ) * a (c 3) 2)]
  have e3_10 : (c 3).val ≠ (c 10).val := by
    intro h
    have h1 := key 3
    have h2 := key 10
    rw [← Fin.ext h] at h2
    have hu := ha (c 3)
    simp only [hP, dotProduct, Fin.sum_univ_three, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h1 h2 hu
    nlinarith [sq_nonneg ((2 : ℝ) * a (c 3) 0 + (1 : ℝ) * a (c 3) 1 + (-1 : ℝ) * a (c 3) 2)]
  have e3_12 : (c 3).val ≠ (c 12).val := by
    intro h
    have h1 := key 3
    have h2 := key 12
    rw [← Fin.ext h] at h2
    have hu := ha (c 3)
    simp only [hP, dotProduct, Fin.sum_univ_three, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h1 h2 hu
    nlinarith [sq_nonneg ((2 : ℝ) * a (c 3) 0 + (-1 : ℝ) * a (c 3) 1 + (1 : ℝ) * a (c 3) 2)]
  have e4_9 : (c 4).val ≠ (c 9).val := by
    intro h
    have h1 := key 4
    have h2 := key 9
    rw [← Fin.ext h] at h2
    have hu := ha (c 4)
    simp only [hP, dotProduct, Fin.sum_univ_three, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h1 h2 hu
    nlinarith [sq_nonneg ((-2 : ℝ) * a (c 4) 0 + (1 : ℝ) * a (c 4) 1 + (1 : ℝ) * a (c 4) 2)]
  have e4_11 : (c 4).val ≠ (c 11).val := by
    intro h
    have h1 := key 4
    have h2 := key 11
    rw [← Fin.ext h] at h2
    have hu := ha (c 4)
    simp only [hP, dotProduct, Fin.sum_univ_three, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h1 h2 hu
    nlinarith [sq_nonneg ((-2 : ℝ) * a (c 4) 0 + (-1 : ℝ) * a (c 4) 1 + (-1 : ℝ) * a (c 4) 2)]
  have e5_6 : (c 5).val ≠ (c 6).val := by
    intro h
    have h1 := key 5
    have h2 := key 6
    rw [← Fin.ext h] at h2
    have hu := ha (c 5)
    simp only [hP, dotProduct, Fin.sum_univ_three, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h1 h2 hu
    nlinarith [sq_nonneg ((0 : ℝ) * a (c 5) 0 + (-2 : ℝ) * a (c 5) 1 + (0 : ℝ) * a (c 5) 2)]
  have e5_11 : (c 5).val ≠ (c 11).val := by
    intro h
    have h1 := key 5
    have h2 := key 11
    rw [← Fin.ext h] at h2
    have hu := ha (c 5)
    simp only [hP, dotProduct, Fin.sum_univ_three, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h1 h2 hu
    nlinarith [sq_nonneg ((-1 : ℝ) * a (c 5) 0 + (-2 : ℝ) * a (c 5) 1 + (1 : ℝ) * a (c 5) 2)]
  have e5_12 : (c 5).val ≠ (c 12).val := by
    intro h
    have h1 := key 5
    have h2 := key 12
    rw [← Fin.ext h] at h2
    have hu := ha (c 5)
    simp only [hP, dotProduct, Fin.sum_univ_three, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h1 h2 hu
    nlinarith [sq_nonneg ((1 : ℝ) * a (c 5) 0 + (-2 : ℝ) * a (c 5) 1 + (-1 : ℝ) * a (c 5) 2)]
  have e6_9 : (c 6).val ≠ (c 9).val := by
    intro h
    have h1 := key 6
    have h2 := key 9
    rw [← Fin.ext h] at h2
    have hu := ha (c 6)
    simp only [hP, dotProduct, Fin.sum_univ_three, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h1 h2 hu
    nlinarith [sq_nonneg ((-1 : ℝ) * a (c 6) 0 + (2 : ℝ) * a (c 6) 1 + (-1 : ℝ) * a (c 6) 2)]
  have e6_10 : (c 6).val ≠ (c 10).val := by
    intro h
    have h1 := key 6
    have h2 := key 10
    rw [← Fin.ext h] at h2
    have hu := ha (c 6)
    simp only [hP, dotProduct, Fin.sum_univ_three, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h1 h2 hu
    nlinarith [sq_nonneg ((1 : ℝ) * a (c 6) 0 + (2 : ℝ) * a (c 6) 1 + (1 : ℝ) * a (c 6) 2)]
  have e7_8 : (c 7).val ≠ (c 8).val := by
    intro h
    have h1 := key 7
    have h2 := key 8
    rw [← Fin.ext h] at h2
    have hu := ha (c 7)
    simp only [hP, dotProduct, Fin.sum_univ_three, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h1 h2 hu
    nlinarith [sq_nonneg ((0 : ℝ) * a (c 7) 0 + (0 : ℝ) * a (c 7) 1 + (2 : ℝ) * a (c 7) 2)]
  have e7_10 : (c 7).val ≠ (c 10).val := by
    intro h
    have h1 := key 7
    have h2 := key 10
    rw [← Fin.ext h] at h2
    have hu := ha (c 7)
    simp only [hP, dotProduct, Fin.sum_univ_three, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h1 h2 hu
    nlinarith [sq_nonneg ((1 : ℝ) * a (c 7) 0 + (-1 : ℝ) * a (c 7) 1 + (-2 : ℝ) * a (c 7) 2)]
  have e7_11 : (c 7).val ≠ (c 11).val := by
    intro h
    have h1 := key 7
    have h2 := key 11
    rw [← Fin.ext h] at h2
    have hu := ha (c 7)
    simp only [hP, dotProduct, Fin.sum_univ_three, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h1 h2 hu
    nlinarith [sq_nonneg ((1 : ℝ) * a (c 7) 0 + (-1 : ℝ) * a (c 7) 1 + (2 : ℝ) * a (c 7) 2)]
  have e8_9 : (c 8).val ≠ (c 9).val := by
    intro h
    have h1 := key 8
    have h2 := key 9
    rw [← Fin.ext h] at h2
    have hu := ha (c 8)
    simp only [hP, dotProduct, Fin.sum_univ_three, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h1 h2 hu
    nlinarith [sq_nonneg ((1 : ℝ) * a (c 8) 0 + (1 : ℝ) * a (c 8) 1 + (-2 : ℝ) * a (c 8) 2)]
  have e8_12 : (c 8).val ≠ (c 12).val := by
    intro h
    have h1 := key 8
    have h2 := key 12
    rw [← Fin.ext h] at h2
    have hu := ha (c 8)
    simp only [hP, dotProduct, Fin.sum_univ_three, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h1 h2 hu
    nlinarith [sq_nonneg ((1 : ℝ) * a (c 8) 0 + (1 : ℝ) * a (c 8) 1 + (2 : ℝ) * a (c 8) 2)]
  have b : ∀ i, (c i).val < 3 := fun i => (c i).isLt
  have := b 0; have := b 1; have := b 2; have := b 3; have := b 4; have := b 5; have := b 6
  have := b 7; have := b 8; have := b 9; have := b 10; have := b 11; have := b 12
  omega
