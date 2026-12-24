import OMAReductions.R_OeisA218656_conjecture_2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 2300 < n at n = 2600.
-/

namespace OMA.R_OeisA218656_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 2300 < n → n ≤ 2600 → 1000 < n → ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 2 + (2 * n + 1 - x) ^ 2)

def H2 : Prop :=
  ∀ n : ℕ, 2600 < n → 1000 < n → ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 2 + (2 * n + 1 - x) ^ 2)

theorem main : H1 → H2 → OMA.R_OeisA218656_conjecture_2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn h1k
  by_cases hle : n ≤ 2600
  · exact h1 n hn hle h1k
  · exact h2 n (by omega) h1k

end OMA.R_OeisA218656_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1
