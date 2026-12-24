import OMAReductions.R_OeisA55487_conjecture_R1_H1_R1_H2_R1

/-!
Split tail 241 ≤ n at n = 260.
-/

namespace OMA.R_OeisA55487_conjecture_R1_H1_R1_H2_R1_H2_R1

open OeisA55487

def H1 : Prop :=
  ∀ n : ℕ, 241 ≤ n → n ≤ 260 → ¬ (n.factorial + 1).Prime → ∃ a : ℕ, 1 ≤ a ∧ 2 * a ∣ n.factorial ∧ 4 * a ^ 2 ≤ n.factorial ∧ (2 * a + 1).Prime ∧ (n.factorial / (2 * a) + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 260 < n → ¬ (n.factorial + 1).Prime → ∃ a : ℕ, 1 ≤ a ∧ 2 * a ∣ n.factorial ∧ 4 * a ^ 2 ≤ n.factorial ∧ (2 * a + 1).Prime ∧ (n.factorial / (2 * a) + 1).Prime

theorem main : H1 → H2 → OMA.R_OeisA55487_conjecture_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hn hnp
  by_cases hle : n ≤ 260
  · exact h1 n hn hle hnp
  · exact h2 n (by omega) hnp

end OMA.R_OeisA55487_conjecture_R1_H1_R1_H2_R1_H2_R1
