import OMAReductions.R_arxiv_2207_02509_R1
import Mathlib

theorem OMA.solution : OMA.R_arxiv_2207_02509_R1.H1 := by
  intro p x₁ y₁ x₂ y₂ hne h1 h2
  dsimp only
  intro e he
  have hd : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hm : (y₂ - y₁) / (x₂ - x₁) * (x₂ - x₁) = y₂ - y₁ := div_mul_cancel₀ _ hd
  generalize (y₂ - y₁) / (x₂ - x₁) = m at hm ⊢
  have hy2 : y₂ = y₁ + m * (x₂ - x₁) := by linear_combination -hm
  subst hy2
  have key : (x₂ - x₁) * ((x₁ - e) * (x₂ - e) * (m ^ 2 - x₁ - x₂ - e)
      - (y₁ + m * (e - x₁)) ^ 2) = 0 := by
    linear_combination (e - x₂) * h1 + (x₁ - e) * h2 - (x₂ - x₁) * he
  rcases mul_eq_zero.mp key with h | h
  · exact absurd h hd
  · linear_combination h
