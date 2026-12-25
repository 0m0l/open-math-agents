import OMAReductions.R_OeisA34693_exists_k_stronger_R2
import Mathlib

/-! Split at the least positive n. -/

namespace OMA.R_OeisA34693_exists_k_stronger_R2_H2_R1
def H1 : Prop := ∀ n : ℕ, 0 < n → n = 1 → ∃ k : ℕ, (k - 1) ^ 4 < n ^ 3 ∧ (n * k + 1).Prime
def H2 : Prop := ∀ n : ℕ, 0 < n → n ≠ 1 → ∃ k : ℕ, (k - 1) ^ 4 < n ^ 3 ∧ (n * k + 1).Prime
theorem main : H1 → H2 → OMA.R_OeisA34693_exists_k_stronger_R2.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 1
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_OeisA34693_exists_k_stronger_R2_H2_R1
