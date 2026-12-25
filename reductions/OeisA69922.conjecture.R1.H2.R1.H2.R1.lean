import OMAReductions.R_OeisA69922_conjecture_R1_H2_R1

/-!
Split tail 9 < n at n = 309.
-/

namespace OMA.R_OeisA69922_conjecture_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 9 < n → n ≤ 309 → n % 2 = 1 → ∃ k : ℕ, 2 ≤ k ∧ k ≤ n ^ 2 ∧ k % 2 = 0 ∧ (n ^ n + k).Prime

def H2 : Prop :=
  ∀ n : ℕ, 309 < n → n % 2 = 1 → ∃ k : ℕ, 2 ≤ k ∧ k ≤ n ^ 2 ∧ k % 2 = 0 ∧ (n ^ n + k).Prime

theorem main : H1 → H2 → OMA.R_OeisA69922_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 309
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA69922_conjecture_R1_H2_R1_H2_R1
