import OMAReductions.R_OeisA218656_conjecture_4_R1_H2_R1_H2_R1

/-!
Split tail 499999 < n at n = 500300.
-/

namespace OMA.R_OeisA218656_conjecture_4_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 499999 < n → n ≤ 500300 → Odd n → ¬ (2 * n + 1).Prime → ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ x.Coprime (2 * n + 1 - x) ∧ ∀ q : ℕ, q.Prime → q % 32 = 1 → q ^ 2 ≤ x ^ 16 + (2 * n + 1 - x) ^ 16 → ¬ q ∣ x ^ 16 + (2 * n + 1 - x) ^ 16

def H2 : Prop :=
  ∀ n : ℕ, 500300 < n → Odd n → ¬ (2 * n + 1).Prime → ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ x.Coprime (2 * n + 1 - x) ∧ ∀ q : ℕ, q.Prime → q % 32 = 1 → q ^ 2 ≤ x ^ 16 + (2 * n + 1 - x) ^ 16 → ¬ q ∣ x ^ 16 + (2 * n + 1 - x) ^ 16

theorem main : H1 → H2 → OMA.R_OeisA218656_conjecture_4_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn ho hcomp
  by_cases hle : n ≤ 500300
  · exact h1 n hn hle ho hcomp
  · exact h2 n (by omega) ho hcomp

end OMA.R_OeisA218656_conjecture_4_R1_H2_R1_H2_R1_H2_R1
