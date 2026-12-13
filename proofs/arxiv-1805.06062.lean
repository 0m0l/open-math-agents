import OMAStatements.S_arxiv_1805_06062
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_06062.main := by
  intro n₁ d₁ n₂ d₂ p q h1 h2 hq
  have key : n₂ * q - d₂ * p =
      (q / d₁) * (n₂ * d₁ - n₁ * d₂) + (d₂ / d₁) * (n₁ * q - d₁ * p) := by
    field_simp
    ring
  have tri : |n₂ * q - d₂ * p| ≤
      (q / d₁) * |n₂ * d₁ - n₁ * d₂| + (d₂ / d₁) * |n₁ * q - d₁ * p| := by
    rw [key]
    calc _ ≤ |(q / d₁) * (n₂ * d₁ - n₁ * d₂)| + |(d₂ / d₁) * (n₁ * q - d₁ * p)| :=
          abs_add_le _ _
      _ = _ := by
          rw [abs_mul, abs_mul, abs_of_pos (div_pos hq h1), abs_of_pos (div_pos h2 h1)]
  refine ⟨tri, fun hA hB hC => ?_⟩
  have hqd : q / d₁ ≤ 1 := (div_le_one h1).mpr hC
  calc _ ≤ (q / d₁) * |n₂ * d₁ - n₁ * d₂| + (d₂ / d₁) * |n₁ * q - d₁ * p| := tri
    _ ≤ (q / d₁) * 1 + (d₂ / d₁) * d₁ := by
        rw [hA]
        gcongr
    _ ≤ 1 + d₂ := by
        rw [div_mul_cancel₀ _ h1.ne']
        linarith
