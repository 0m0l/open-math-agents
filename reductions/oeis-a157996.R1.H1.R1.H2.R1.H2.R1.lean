import OMAReductions.R_oeis_a157996_R1_H1_R1_H2_R1
import Mathlib

/-!
Split tail 550 < q at q = 850.
-/

namespace OMA.R_oeis_a157996_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ q : ℕ, 550 < q → q ≤ 850 → q.Prime → ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂

def H2 : Prop :=
  ∀ q : ℕ, 850 < q → q.Prime → ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂

theorem main : H1 → H2 → OMA.R_oeis_a157996_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 q hq hp
  by_cases hle : q ≤ 850
  · exact h1 q hq hle hp
  · exact h2 q (by omega) hp

end OMA.R_oeis_a157996_R1_H1_R1_H2_R1_H2_R1
