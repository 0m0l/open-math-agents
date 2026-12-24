import OMAReductions.R_oeis_a236243_R1_H2_R2

namespace OMA.R_oeis_a236243_R1_H2_R2_H2_R1

open OMA.S_oeis_a236243 (IsA235598)

/-- Pell case where `2 * s ^ 2 + 1` is a perfect square, forcing `a n + 1 = s ^ 2`. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsA235598 a → ∀ s : ℕ, 6 ≤ s → s % 4 = 2 →
    (∃ w : ℕ, w ^ 2 = 2 * s ^ 2 + 1) →
    (∃ n : ℕ, a n + 1 = s ^ 2)

/-- Non-Pell case where `2 * s ^ 2 + 1` is not a perfect square. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsA235598 a → ∀ s : ℕ, 6 ≤ s → s % 4 = 2 →
    (∀ w : ℕ, w ^ 2 ≠ 2 * s ^ 2 + 1) →
    (∃ n : ℕ, a n + 1 = s ^ 2) ∨ (∃ n : ℕ, a n = s ^ 2 + 1)

theorem main : H1 → H2 → OMA.R_oeis_a236243_R1_H2_R2.H2 := by
  intro h1 h2 a ha s hs hmod
  classical
  by_cases hp : ∃ w : ℕ, w ^ 2 = 2 * s ^ 2 + 1
  · exact Or.inl (h1 a ha s hs hmod hp)
  · have hnp : ∀ w : ℕ, w ^ 2 ≠ 2 * s ^ 2 + 1 := fun w hw => hp ⟨w, hw⟩
    rcases h2 a ha s hs hmod hnp with hl | hr
    · exact Or.inl hl
    · exact Or.inr ⟨hnp, hr⟩

end OMA.R_oeis_a236243_R1_H2_R2_H2_R1
