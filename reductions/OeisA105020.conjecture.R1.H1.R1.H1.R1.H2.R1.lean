import OMAReductions.R_OeisA105020_conjecture_R1_H1_R1_H1_R1
import Mathlib

/-!
Split tail 200 < m at m = 500.
-/

namespace OMA.R_OeisA105020_conjecture_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 200 < m → m ≤ 500 → ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * m

def H2 : Prop :=
  ∀ m : ℕ, 500 < m → ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * m

theorem main : H1 → H2 → OMA.R_OeisA105020_conjecture_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 m hm
  by_cases hle : m ≤ 500
  · exact h1 m hm hle
  · exact h2 m (by omega)

end OMA.R_OeisA105020_conjecture_R1_H1_R1_H1_R1_H2_R1
