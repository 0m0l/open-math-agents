import OMAReductions.R_oeis_a253647_R1_H3_R1_H1_R1

/-!
Split tail 50 ≤ r at r = 350.
-/

namespace OMA.R_oeis_a253647_R1_H3_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ r : ℕ, 50 ≤ r → r ≤ 350 → r < 100 → r % 2 = 1 → r % 4 = 1 → ¬ 5 ∣ r →
    (∀ k : ℕ, 1 ≤ k → k ≤ 6 → 10 ≤ r ^ k % 100 ∧ r ^ k % 10 ≠ 0) →
    Set.Finite {q : ℕ | ∀ k : ℕ, 1 ≤ k → k ≤ 6 →
      0 ∉ Nat.digits 10 ((100 * q + r) ^ k / 100)}

def H2 : Prop :=
  ∀ r : ℕ, 350 < r → r < 100 → r % 2 = 1 → r % 4 = 1 → ¬ 5 ∣ r →
    (∀ k : ℕ, 1 ≤ k → k ≤ 6 → 10 ≤ r ^ k % 100 ∧ r ^ k % 10 ≠ 0) →
    Set.Finite {q : ℕ | ∀ k : ℕ, 1 ≤ k → k ≤ 6 →
      0 ∉ Nat.digits 10 ((100 * q + r) ^ k / 100)}

theorem main : H1 → H2 → OMA.R_oeis_a253647_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 r hlo
  by_cases hle : r ≤ 350
  · exact h1 r hlo hle
  · exact h2 r (by omega)

end OMA.R_oeis_a253647_R1_H3_R1_H1_R1_H2_R1
