import OMAReductions.R_mo_436469_R1

open Polynomial

private lemma int_gap (x : ℤ) (hx : x ≠ 0) : 1 ≤ |(x : ℝ)| := by
  have h : (1 : ℤ) ≤ |x| := Int.add_one_le_of_lt (abs_pos.mpr hx)
  exact_mod_cast h

-- Follow the cancellation argument in the reduction by @bigdegenenergy.
theorem OMA.solution : OMA.R_mo_436469_R1.H1 := by
  intro a ha
  refine ⟨min 1 |a.im| / 2, by positivity, ?_⟩
  intro M p q hp hq bp bq ep eq
  let r := C p.leadingCoeff * q - C q.leadingCoeff * p
  have small : ‖aeval a r‖ < min 1 |a.im| := by
    simp only [r, map_sub, map_mul, eq_intCast, map_intCast]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_intCast]
    have h₁ := (mul_le_mul_of_nonneg_right (bp p.natDegree) (norm_nonneg (aeval a q))).trans_lt eq
    have h₂ := (mul_le_mul_of_nonneg_right (bq q.natDegree) (norm_nonneg (aeval a p))).trans_lt ep
    unfold leadingCoeff
    linarith
  have deg : r.natDegree ≤ 1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    simp only [r, coeff_sub, coeff_C_mul]
    by_cases h : i = 2
    · subst i
      simp only [leadingCoeff, hp, hq, mul_comm, sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (show q.natDegree < i by omega),
          coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by omega)]
      ring
  obtain ⟨x,y,e⟩ := exists_eq_X_add_C_of_natDegree_le_one deg
  rw [e] at small
  simp only [map_add, map_mul, aeval_X, eq_intCast, map_intCast] at small
  have hx : x = 0 := by
    by_contra ne
    have h := (Complex.abs_im_le_norm _).trans_lt (small.trans_le (min_le_right _ _))
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_im, Complex.intCast_re,
      zero_mul, add_zero, abs_mul] at h
    exact (not_lt_of_ge (le_mul_of_one_le_left (abs_nonneg a.im) (int_gap x ne))) h
  subst x
  have hy : y = 0 := by
    by_contra ne
    have h := small.trans_le (min_le_left _ _)
    rw [Int.cast_zero, zero_mul, zero_add, Complex.norm_intCast] at h
    exact (int_gap y ne).not_gt h
  apply sub_eq_zero.mp
  change r = 0
  simp [e, hy]
