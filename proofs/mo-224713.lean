import OMAStatements.S_mo_224713

theorem OMA.solution : type_of% @OMA.S_mo_224713.main := by
  intro a h s i
  set r := Real.exp (-a) with e
  have p : 0 < r := Real.exp_pos _
  have q : r < 1 := by simpa [e]
  have b (n : ℕ) : ‖(Real.exp (-a * n) : ℂ) * ((n : ℂ) + 1) ^ (-s)‖ ≤ r ^ n := by
    rw [norm_mul, show (n : ℂ) + 1 = ((n + 1 : ℝ) : ℂ) by simp, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_comm (-a), Real.exp_nat_mul]
    exact mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by simpa using i.le))
  have S := Summable.of_norm_bounded (summable_geometric_of_lt_one p.le q) b
  have B := tsum_of_norm_bounded ((hasSum_geometric_of_lt_one p.le q).mul_left r) fun n => (b (n + 1)).trans_eq (pow_succ' r n)
  rw [← div_eq_mul_inv, ← add_sub_cancel_left (∑ i ∈ Finset.range 1, _) (∑' _, _), S.sum_add_tsum_nat_add 1] at B
  simp only [Finset.sum_range_one, CharP.cast_eq_zero, mul_zero, Real.exp_zero, zero_add, Complex.one_cpow, Complex.ofReal_one, mul_one] at B
  refine ⟨S, B, fun l z => ?_⟩
  rw [z, zero_sub, norm_neg, norm_one, le_div_iff₀ (by linarith)] at B
  have : r < 2⁻¹ := by
    rw [e, Real.exp_neg]
    exact inv_strictAnti₀ two_pos ((Real.log_lt_iff_lt_exp two_pos).1 l)
  linarith
