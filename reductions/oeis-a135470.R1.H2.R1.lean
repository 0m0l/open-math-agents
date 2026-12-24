import OMAReductions.R_oeis_a135470_R1
import Mathlib

/-!
  Threshold split for H2 of oeis-a135470.R1 at B = 13.
  For every B ≤ 13, a = 13 and p = 16369 satisfy B ≤ a, 2 ≤ a, 5 ≤ p, p.Prime,
  and 16369 + 13 + 2 = 16384 = 2^14. The leftover is every B > 13.
-/

namespace OMA.R_oeis_a135470_R1_H2_R1

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 13 → ∃ a p : ℕ, B ≤ a ∧ 2 ≤ a ∧ 5 ≤ p ∧ p.Prime ∧ p + a + 2 = 2 ^ (a + 1)

def H2 : Prop :=
  ∀ B : ℕ, 13 < B → ∃ a p : ℕ, B ≤ a ∧ 2 ≤ a ∧ 5 ≤ p ∧ p.Prime ∧ p + a + 2 = 2 ^ (a + 1)

theorem H1_holds : H1 := by
  intro B hB
  exact ⟨13, 16369, hB, by omega, by omega, by norm_num, by norm_num⟩

theorem main : H1 → H2 → OMA.R_oeis_a135470_R1.H2 := by
  intro h1 h2 B
  rcases Nat.lt_or_ge 13 B with h | h
  · exact h2 B h
  · exact h1 B h

end OMA.R_oeis_a135470_R1_H2_R1
