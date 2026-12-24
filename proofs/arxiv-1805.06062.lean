import OMAStatements.S_arxiv_1805_06062

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_06062.main := by
  intro n₁ d₁ n₂ d₂ p q h1 h2 h3
  have key : n₂ * q - d₂ * p = (q / d₁) * (n₂ * d₁ - n₁ * d₂) + (d₂ / d₁) * (n₁ * q - d₁ * p) := by
    field_simp
    ring
  have e1 : |n₂ * q - d₂ * p| ≤ (q / d₁) * |n₂ * d₁ - n₁ * d₂| + (d₂ / d₁) * |n₁ * q - d₁ * p| := by
    rw [key]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (div_pos h3 h1), abs_of_pos (div_pos h2 h1)]
  refine ⟨e1, fun ha hb hq => ?_⟩
  refine e1.trans ?_
  rw [ha]
  have : (d₂ / d₁) * |n₁ * q - d₁ * p| ≤ (d₂ / d₁) * d₁ := mul_le_mul_of_nonneg_left hb (div_pos h2 h1).le
  have h4 : q / d₁ * 1 ≤ 1 := by
    rw [mul_one, div_le_one h1]; exact hq
  have h5 : d₂ / d₁ * d₁ = d₂ := by field_simp
  linarith
