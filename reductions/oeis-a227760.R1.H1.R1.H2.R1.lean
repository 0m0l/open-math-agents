import OMAReductions.R_oeis_a227760_R1_H1_R1

/-!
Split tail 2 ≤ k at k = 302.
-/

namespace OMA.R_oeis_a227760_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≤ 302 → ArithmeticFunction.sigma 1 k = 2 * k - 1 →
    (IsSquare k ∨ ∃ r : ℕ, k = 2 * r ^ 2) → ∃ q : ℕ, k = 2 ^ q

def H2 : Prop :=
  ∀ k : ℕ, 302 < k → ArithmeticFunction.sigma 1 k = 2 * k - 1 →
    (IsSquare k ∨ ∃ r : ℕ, k = 2 * r ^ 2) → ∃ q : ℕ, k = 2 ^ q

theorem main : H1 → H2 → OMA.R_oeis_a227760_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 302
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a227760_R1_H1_R1_H2_R1
