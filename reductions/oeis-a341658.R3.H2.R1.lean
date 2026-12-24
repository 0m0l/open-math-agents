import OMAReductions.R_oeis_a341658_R3
import Mathlib

/-
  Threshold split for H2 of oeis-a341658.R3 at B = 1000.
  For B ≤ 1000, t = 1009 yields primes (1009, 6053, 12107).
  The leftover is the same statement for B > 1000.
-/

namespace OMA.R_oeis_a341658_R3_H2_R1

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 1000 → ∃ t : ℕ, B < t ∧ ((t.Prime ∧ (6 * t - 1).Prime ∧ (12 * t - 1).Prime) ∨ ((3 * t + 1).Prime ∧ (2 * t + 1).Prime ∧ (12 * t + 5).Prime) ∨ ((2 * t + 1).Prime ∧ (3 * t + 2).Prime ∧ (12 * t + 7).Prime) ∨ (t.Prime ∧ (6 * t + 1).Prime ∧ (12 * t + 1).Prime))

def H2 : Prop :=
  ∀ B : ℕ, 1000 < B → ∃ t : ℕ, B < t ∧ ((t.Prime ∧ (6 * t - 1).Prime ∧ (12 * t - 1).Prime) ∨ ((3 * t + 1).Prime ∧ (2 * t + 1).Prime ∧ (12 * t + 5).Prime) ∨ ((2 * t + 1).Prime ∧ (3 * t + 2).Prime ∧ (12 * t + 7).Prime) ∨ (t.Prime ∧ (6 * t + 1).Prime ∧ (12 * t + 1).Prime))

theorem H1_holds : H1 := by
  intro B hB
  exact ⟨1009, by omega, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩

theorem main : H1 → H2 → OMA.R_oeis_a341658_R3.H2 := by
  intro h1 h2 B
  rcases Nat.lt_or_ge 1000 B with h | h
  · exact h2 B h
  · exact h1 B h

end OMA.R_oeis_a341658_R3_H2_R1
