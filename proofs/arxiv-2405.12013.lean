import OMAStatements.S_arxiv_2405_12013

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_12013.main := by
  intro n c₁ c₂ d _ _ hcn hd hquad k _ hkn
  have hL : ∑ i ∈ Finset.range k, d i ≤ k * c₁ := by
    simpa using Finset.sum_le_sum (s := Finset.range k) fun i hi => (hd i (by simp at hi; omega)).2
  have hR : ((n : ℤ) - k) * min c₂ (k : ℤ) ≤ ∑ i ∈ Finset.range (n - k), min (d (k + i)) (k : ℤ) := by
    simpa [Nat.cast_sub hkn] using Finset.sum_le_sum (s := Finset.range (n - k)) fun i hi =>
      min_le_min_right (k : ℤ) (hd (k + i) (by simp at hi; omega)).1
  rcases le_or_gt (k : ℤ) c₂ with hkc | hkc
  · rw [min_eq_right hkc] at hR
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ k by omega) (show (0 : ℤ) ≤ (n : ℤ) - 1 - c₁ by omega)]
  · rw [min_eq_left hkc.le] at hR; nlinarith [sq_nonneg (2 * (k : ℤ) - c₁ - c₂ - 1)]
