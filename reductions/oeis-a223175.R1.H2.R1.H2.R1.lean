import OMAReductions.R_oeis_a223175_R1_H2_R1
import Mathlib

/-!
Split tail 40151 < m at m = 40451.
-/

namespace OMA.R_oeis_a223175_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 40151 < m → m ≤ 40451 → Odd m → 17 < m → m ≠ 25 → m ≠ 49 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q

def H2 : Prop :=
  ∀ m : ℕ, 40451 < m → Odd m → 17 < m → m ≠ 25 → m ≠ 49 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q

theorem main : H1 → H2 → OMA.R_oeis_a223175_R1_H2_R1.H2 := by
  intro h1 h2 m hm ho h17 h25 h49
  by_cases hle : m ≤ 40451
  · exact h1 m hm hle ho h17 h25 h49
  · exact h2 m (by omega) ho h17 h25 h49

end OMA.R_oeis_a223175_R1_H2_R1_H2_R1
