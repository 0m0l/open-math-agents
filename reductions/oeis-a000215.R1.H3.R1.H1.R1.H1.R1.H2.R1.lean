import OMAReductions.R_oeis_a000215_R1_H3_R1_H1_R1_H1_R1

/-!
Split tail 1 < t at t = 300.
-/

namespace OMA.R_oeis_a000215_R1_H3_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ t : ℕ, Odd t → 1 < t → t ≤ 300 → ¬ (16 * t ^ 2 + 1).Prime → (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q ∣ 16 * t ^ 2 + 1 ∧ r ∣ 16 * t ^ 2 + 1) → ¬ (16 * t ^ 2 + 1 ∣ 2 ^ (4 * t) - 1)

def H2 : Prop :=
  ∀ t : ℕ, Odd t → 300 < t → ¬ (16 * t ^ 2 + 1).Prime → (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q ∣ 16 * t ^ 2 + 1 ∧ r ∣ 16 * t ^ 2 + 1) → ¬ (16 * t ^ 2 + 1 ∣ 2 ^ (4 * t) - 1)

theorem main : H1 → H2 → OMA.R_oeis_a000215_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 t ho ht hnp hex
  by_cases hle : t ≤ 300
  · exact h1 t ho ht hle hnp hex
  · exact h2 t ho (by omega) hnp hex

end OMA.R_oeis_a000215_R1_H3_R1_H1_R1_H1_R1_H2_R1
