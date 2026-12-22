import OMAReductions.R_OeisA237578_conjecture_3_R1_H2_R1

theorem OMA.solution :
    OMA.R_OeisA237578_conjecture_3_R1_H2_R1.H1 := by
  intro hcore n hn
  obtain ⟨k, hk, hsq, hp⟩ := hcore n hn
  refine ⟨k, hk, ?_, hp⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  by_cases hk3 : k ≤ 3
  · have hk3R : (k : ℝ) ≤ 3 := by exact_mod_cast hk3
    linarith [Real.sqrt_pos.mpr hn_pos]
  · push_neg at hk3
    have hsub : ((k - 3 : ℕ) : ℝ) = (k : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega : 3 ≤ k)]
      norm_num
    have hsqR : ((k : ℝ) - 3) ^ 2 < (3 * Real.sqrt (n : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le]
      have h : ((k - 3 : ℕ) : ℝ) ^ 2 < 9 * (n : ℝ) := by exact_mod_cast hsq
      rw [hsub] at h
      linarith
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
