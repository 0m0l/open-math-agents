import OMAReductions.R_Andrica_andrica_conjecture_R1_H2_R1_H2_R1

/-!
Split tail 1000^2 < n at 1000^2 + 1000.
-/

namespace OMA.R_Andrica_andrica_conjecture_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1000 ^ 2 < n → n ≤ 1000 ^ 2 + 1000 → IsPrimePow n → ¬ n.Prime → ¬ IsSquare n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ q - p < n.sqrt

def H2 : Prop :=
  ∀ n : ℕ, 1000 ^ 2 + 1000 < n → IsPrimePow n → ¬ n.Prime → ¬ IsSquare n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ q - p < n.sqrt

theorem main : H1 → H2 → OMA.R_Andrica_andrica_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn hpp hnp hns
  by_cases hle : n ≤ 1000 ^ 2 + 1000
  · exact h1 n hn hle hpp hnp hns
  · exact h2 n (by omega) hpp hnp hns

end OMA.R_Andrica_andrica_conjecture_R1_H2_R1_H2_R1_H2_R1
