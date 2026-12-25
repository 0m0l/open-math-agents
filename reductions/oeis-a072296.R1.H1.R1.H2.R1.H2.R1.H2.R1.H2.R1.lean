import OMAReductions.R_oeis_a072296_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 510 < m at m = 810.
-/

namespace OMA.R_oeis_a072296_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 510 < m → m ≤ 810 → (m % 6 = 2 ∨ m % 6 = 4) → ¬ (m / 2).Prime → ¬ (m - 3).Prime → ¬ (m - 5).Prime → ¬ (m - 7).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m

def H2 : Prop :=
  ∀ m : ℕ, 810 < m → (m % 6 = 2 ∨ m % 6 = 4) → ¬ (m / 2).Prime → ¬ (m - 3).Prime → ¬ (m - 5).Prime → ¬ (m - 7).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m

theorem main : H1 → H2 → OMA.R_oeis_a072296_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hm hc hnp1 hnp2 hnp3 hnp4
  by_cases hle : m ≤ 810
  · exact h1 m hm hle hc hnp1 hnp2 hnp3 hnp4
  · exact h2 m (by omega) hc hnp1 hnp2 hnp3 hnp4

end OMA.R_oeis_a072296_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
