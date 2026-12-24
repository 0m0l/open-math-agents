import OMAReductions.R_oeis_a185046_R1_H2_R1
import Mathlib

/-!
Split tail 306 < m at m = 606.
-/

namespace OMA.R_oeis_a185046_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 306 < m → m ≤ 606 → (Odd m → (¬ ∃ c : ℕ, m = c ^ 3) → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m + 2 * q = p ^ 3)

def H2 : Prop :=
  ∀ m : ℕ, 606 < m → (Odd m → (¬ ∃ c : ℕ, m = c ^ 3) → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m + 2 * q = p ^ 3)

theorem main : H1 → H2 → OMA.R_oeis_a185046_R1_H2_R1.H2 := by
  intro h1 h2 m hm
  by_cases hle : m ≤ 606
  · exact h1 m hm hle
  · exact h2 m (by omega)

end OMA.R_oeis_a185046_R1_H2_R1_H2_R1
