import OMAReductions.R_oeis_a179479_R1_H1_R1
import Mathlib

/-
  Threshold split for H1 of oeis-a179479.R1.H1.R1 at B = 1000.
  For B ≤ 1000, prime triplet (1091, 1093, 1097) witnesses the bound.
  The leftover is the same statement for B > 1000.
-/

namespace OMA.R_oeis_a179479_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 1000 → ∃ p : ℕ, B < p ∧ p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime

def H2 : Prop :=
  ∀ B : ℕ, 1000 < B → ∃ p : ℕ, B < p ∧ p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime

theorem H1_holds : H1 := by
  intro B hB
  exact ⟨1091, by omega, by norm_num, by norm_num, by norm_num⟩

theorem main : H1 → H2 → OMA.R_oeis_a179479_R1_H1_R1.H1 := by
  intro h1 h2 B
  rcases Nat.lt_or_ge 1000 B with h | h
  · exact h2 B h
  · exact h1 B h

end OMA.R_oeis_a179479_R1_H1_R1_H1_R1
