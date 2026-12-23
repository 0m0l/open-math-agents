import OMAStatements.S_mo_85330

theorem OMA.solution : type_of% @OMA.S_mo_85330.main := by
  intro n hn x μ₀
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  dsimp only
  constructor
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.sum_add_distrib]
    have hsum : ∑ i : Fin n, (x i + (2 * μ₀ - x i)) = 2 * (n : ℝ) * μ₀ := by
      simp only [add_sub_cancel, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hsum]
    field_simp [hn_ne]
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have h1 : ∀ i : Fin n, (2 * μ₀ - x i - μ₀) ^ 2 = (x i - μ₀) ^ 2 := by
      intro i
      ring
    simp only [h1]
    have h2 : ∑ i : Fin n, (x i - μ₀) ^ 2 =
        ∑ i : Fin n, (x i - (∑ k : Fin n, x k) / (n : ℝ)) ^ 2 +
          (n : ℝ) * ((∑ k : Fin n, x k) / (n : ℝ) - μ₀) ^ 2 := by
      have hexp : ∀ i : Fin n,
          (x i - μ₀) ^ 2 =
            (x i - (∑ k : Fin n, x k) / (n : ℝ)) ^ 2 +
            2 * ((∑ k : Fin n, x k) / (n : ℝ) - μ₀) * (x i - (∑ k : Fin n, x k) / (n : ℝ)) +
            ((∑ k : Fin n, x k) / (n : ℝ) - μ₀) ^ 2 := by
        intro i
        ring
      simp_rw [hexp, Finset.sum_add_distrib]
      have hcross : ∑ i : Fin n,
          2 * ((∑ k : Fin n, x k) / (n : ℝ) - μ₀) * (x i - (∑ k : Fin n, x k) / (n : ℝ)) = 0 := by
        rw [← Finset.mul_sum]
        have hzero : ∑ i : Fin n, (x i - (∑ k : Fin n, x k) / (n : ℝ)) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hn_ne]
          ring
        rw [hzero, mul_zero]
      rw [hcross, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← two_mul, h2, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), add_div,
      mul_div_cancel_left₀ _ hn_ne]
