import OMAReductions.R_mo_304310_R1

namespace OMA.R_mo_304310_R1_H2_R1

open OMA.S_mo_304310

/-- Orthogonal support case (`q * p = 0`). -/
def H1 : Prop :=
  ∀ (A : Type) [Ring A] [StarRing A],
    (∀ s : ℕ → A, ∃ e : A, IsStarProjection e ∧
      ∀ b : A, (∀ n, s n * b = 0) ↔ e * b = b) →
    ∀ p x q : A, IsFiniteProjection p → IsStarProjection q → q * p = 0 →
      (∀ b : A, star (x * p) * b = 0 ↔ q * b = 0) →
      x * p ≠ p * x * p → IsFiniteProjection q

/-- Overlapping support case (`q * p ≠ 0`). -/
def H2 : Prop :=
  ∀ (A : Type) [Ring A] [StarRing A],
    (∀ s : ℕ → A, ∃ e : A, IsStarProjection e ∧
      ∀ b : A, (∀ n, s n * b = 0) ↔ e * b = b) →
    ∀ p x q : A, IsFiniteProjection p → IsStarProjection q → q * p ≠ 0 →
      (∀ b : A, star (x * p) * b = 0 ↔ q * b = 0) →
      x * p ≠ p * x * p → IsFiniteProjection q

theorem main : H1 → H2 → OMA.R_mo_304310_R1.H2 := by
  intro h1 h2 A _ _ hB p x q hp hq hk hne
  by_cases horth : q * p = 0
  · exact h1 A hB p x q hp hq horth hk hne
  · exact h2 A hB p x q hp hq horth hk hne

end OMA.R_mo_304310_R1_H2_R1
