import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R2_H1_R2_H2_R1

-- Credit: @rickyars

theorem OMA.solution : OMA.R_Erdos366_erdos_366_variants_weaker_R2_H1_R2_H2_R1.H1 := by
  intro A B U V x₀ x₁ x₂ h
  simp only [x₀, x₁, x₂] at h ⊢
  zify at h ⊢
  set m : ℤ := B * V ^ 3 - A * U ^ 3
  have h4 : m ^ 4 = 1 := by linear_combination h
  have h2 : m ^ 2 = 1 := by nlinarith [sq_nonneg m, sq_nonneg (m ^ 2 - 1)]
  linear_combination (m ^ 4 + m ^ 2 + 1) * h2
