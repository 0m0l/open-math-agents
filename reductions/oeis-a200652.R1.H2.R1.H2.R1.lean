import OMAReductions.R_oeis_a200652_R1_H2_R1
import Mathlib

/-!
  Threshold split for H2 of oeis-a200652.R1.H2.R1 at x = 10006.
  For every x ≤ 10006, p = 10007 satisfies x < p with both 10007 and 10009 prime.
  The leftover is every x > 10006.
-/

namespace OMA.R_oeis_a200652_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ x : ℕ, x ≤ 10006 → ∃ p : ℕ, x < p ∧ p.Prime ∧ (p + 2).Prime

def H2 : Prop :=
  ∀ x : ℕ, 10006 < x → ∃ p : ℕ, x < p ∧ p.Prime ∧ (p + 2).Prime

theorem H1_holds : H1 := by
  intro x hx
  exact ⟨10007, by omega, by norm_num, by norm_num⟩

theorem main : H1 → H2 → OMA.R_oeis_a200652_R1_H2_R1.H2 := by
  intro h1 h2 x
  rcases Nat.lt_or_ge 10006 x with h | h
  · exact h2 x h
  · exact h1 x h

end OMA.R_oeis_a200652_R1_H2_R1_H2_R1
