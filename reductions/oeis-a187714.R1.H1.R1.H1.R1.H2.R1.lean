import OMAReductions.R_oeis_a187714_R1_H1_R1_H1_R1

/-!
Split tail 222808699 ≤ u at u = 222809699.
-/

namespace OMA.R_oeis_a187714_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ u : ℕ, 222808699 ≤ u → u ≤ 222809699 → (6 * u + 3) ^ 2 < 7148695169714208807 →
    ¬ Nat.Prime ((6 * u + 3) ^ 2 * 2 - 1) →
    ¬ Nat.Prime ((6 * u + 3) ^ 2 * 8 - 1) →
    ∃ j : ℕ, 2 ≤ j ∧ Nat.Prime (2 * ((6 * u + 3) * 2 ^ j) ^ 2 - 1)

def H2 : Prop :=
  ∀ u : ℕ, 222809699 < u → (6 * u + 3) ^ 2 < 7148695169714208807 →
    ¬ Nat.Prime ((6 * u + 3) ^ 2 * 2 - 1) →
    ¬ Nat.Prime ((6 * u + 3) ^ 2 * 8 - 1) →
    ∃ j : ℕ, 2 ≤ j ∧ Nat.Prime (2 * ((6 * u + 3) * 2 ^ j) ^ 2 - 1)

theorem main : H1 → H2 → OMA.R_oeis_a187714_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 u hlo
  by_cases hle : u ≤ 222809699
  · exact h1 u hlo hle
  · exact h2 u (by omega)

end OMA.R_oeis_a187714_R1_H1_R1_H1_R1_H2_R1
