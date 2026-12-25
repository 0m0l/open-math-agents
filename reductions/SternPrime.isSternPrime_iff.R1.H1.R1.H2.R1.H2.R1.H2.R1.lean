import OMAReductions.R_SternPrime_isSternPrime_iff_R1_H1_R1_H2_R1_H2_R1

/-!
Split tail 20000000000000 ≤ q at q = 20000000001000.
-/

namespace OMA.R_SternPrime_isSternPrime_iff_R1_H1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ q : ℕ, 20000000000000 ≤ q → q ≤ 20000000001000 → q.Prime → q % 4 = 3 →
    ∃ b : ℕ, 1 ≤ b ∧ 2 * b ^ 2 < q ∧ (q - 2 * b ^ 2).Prime

def H2 : Prop :=
  ∀ q : ℕ, 20000000001000 < q → q.Prime → q % 4 = 3 →
    ∃ b : ℕ, 1 ≤ b ∧ 2 * b ^ 2 < q ∧ (q - 2 * b ^ 2).Prime

theorem main : H1 → H2 → OMA.R_SternPrime_isSternPrime_iff_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 q hlo
  by_cases hle : q ≤ 20000000001000
  · exact h1 q hlo hle
  · exact h2 q (by omega)

end OMA.R_SternPrime_isSternPrime_iff_R1_H1_R1_H2_R1_H2_R1_H2_R1
