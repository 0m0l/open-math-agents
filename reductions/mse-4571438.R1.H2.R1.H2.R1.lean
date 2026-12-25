import OMAReductions.R_mse_4571438_R1_H2_R1
import Mathlib

/-!
Split tail 30150 < q at q = 30450.
-/

namespace OMA.R_mse_4571438_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ q : ℕ, 30150 < q → q ≤ 30450 → q.Prime → ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ q = 3 * (p₁ - 1) + p₂

def H2 : Prop :=
  ∀ q : ℕ, 30450 < q → q.Prime → ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ q = 3 * (p₁ - 1) + p₂

theorem main : H1 → H2 → OMA.R_mse_4571438_R1_H2_R1.H2 := by
  intro h1 h2 q hq hp
  by_cases hle : q ≤ 30450
  · exact h1 q hq hle hp
  · exact h2 q (by omega) hp

end OMA.R_mse_4571438_R1_H2_R1_H2_R1
