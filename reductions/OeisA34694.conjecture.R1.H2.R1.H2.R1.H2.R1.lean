import OMAReductions.R_OeisA34694_conjecture_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 2800 < m at m = 3100.
-/

namespace OMA.R_OeisA34694_conjecture_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 2800 < m → m ≤ 3100 → ∃ k : ℕ, 0 < k ∧ k < 4 * m ∧ Nat.Coprime (4 * m * k + 1) ((4 * m - 1).factorial)

def H2 : Prop :=
  ∀ m : ℕ, 3100 < m → ∃ k : ℕ, 0 < k ∧ k < 4 * m ∧ Nat.Coprime (4 * m * k + 1) ((4 * m - 1).factorial)

theorem main : H1 → H2 → OMA.R_OeisA34694_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hm
  by_cases hle : m ≤ 3100
  · exact h1 m hm hle
  · exact h2 m (by omega)

end OMA.R_OeisA34694_conjecture_R1_H2_R1_H2_R1_H2_R1
