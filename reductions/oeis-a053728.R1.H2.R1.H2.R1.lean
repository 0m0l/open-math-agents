import OMAReductions.R_oeis_a053728_R1_H2_R1
import Mathlib

/-!
Split tail 154 < q at q = 454.
-/

namespace OMA.R_oeis_a053728_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ q : ℕ, 154 < q → q ≤ 454 → q.Prime → ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * q

def H2 : Prop :=
  ∀ q : ℕ, 454 < q → q.Prime → ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * q

theorem main : H1 → H2 → OMA.R_oeis_a053728_R1_H2_R1.H2 := by
  intro h1 h2 q hq hp
  by_cases hle : q ≤ 454
  · exact h1 q hq hle hp
  · exact h2 q (by omega) hp

end OMA.R_oeis_a053728_R1_H2_R1_H2_R1
