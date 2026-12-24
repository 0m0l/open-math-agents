import OMAReductions.R_OeisA110835_conjecture_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
Split tail 500 < k at k = 800.
-/

namespace OMA.R_OeisA110835_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 500 < k → k ≤ 800 → (∃ p : ℕ, p.Prime ∧ k * (k - 1) < p ∧ p < k * k) ∧ (∃ p : ℕ, p.Prime ∧ k * k < p ∧ p < k * (k + 1))

def H2 : Prop :=
  ∀ k : ℕ, 800 < k → (∃ p : ℕ, p.Prime ∧ k * (k - 1) < p ∧ p < k * k) ∧ (∃ p : ℕ, p.Prime ∧ k * k < p ∧ p < k * (k + 1))

theorem main : H1 → H2 → OMA.R_OeisA110835_conjecture_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hk
  by_cases hle : k ≤ 800
  · exact h1 k hk hle
  · exact h2 k (by omega)

end OMA.R_OeisA110835_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1
