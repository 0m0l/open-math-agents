import OMAReductions.R_oeis_a224794_R1_H2_R1
import Mathlib

/-!
Split tail 308 < m at m = 608.
-/

namespace OMA.R_oeis_a224794_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 308 < m → m ≤ 608 → (Odd m → (¬ ∃ c : ℕ, m = c ^ 3) → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * p = m + q ^ 3)

def H2 : Prop :=
  ∀ m : ℕ, 608 < m → (Odd m → (¬ ∃ c : ℕ, m = c ^ 3) → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * p = m + q ^ 3)

theorem main : H1 → H2 → OMA.R_oeis_a224794_R1_H2_R1.H2 := by
  intro h1 h2 m hm
  by_cases hle : m ≤ 608
  · exact h1 m hm hle
  · exact h2 m (by omega)

end OMA.R_oeis_a224794_R1_H2_R1_H2_R1
