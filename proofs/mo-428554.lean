import OMAStatements.S_mo_428554

theorem OMA.solution : type_of% @OMA.S_mo_428554.main := by
  intro n
  have hae : (∫ x in (0 : ℝ)..1, (1 - x ^ n) / (1 - x)) =
      ∫ x in (0 : ℝ)..1, ∑ k ∈ Finset.range n, x ^ k := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume (1 : ℝ)] with x hx _
    rw [geom_sum_eq hx n, ← neg_sub, ← neg_sub x, neg_div_neg_eq]
  rw [hae, intervalIntegral.integral_finsetSum]
  · simp only [integral_pow, one_pow, ne_eq, add_eq_zero, one_ne_zero, and_false,
      not_false_eq_true, zero_pow, sub_zero]
    rw [Finset.range_eq_Ico]
    have h := Finset.sum_Ico_add' (fun k : ℕ => (1:ℝ) / k) 0 n 1
    simp only [Nat.cast_add, Nat.cast_one, zero_add] at h
    rw [h, Finset.Ico_add_one_right_eq_Icc]
  · intro k _
    exact intervalIntegral.intervalIntegrable_pow k
