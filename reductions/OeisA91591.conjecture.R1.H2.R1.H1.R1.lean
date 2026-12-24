import OMAReductions.R_OeisA91591_conjecture_R1_H2_R1
import Mathlib

/-!
  Threshold split for H1 of OeisA91591.conjecture.R1.H2.R1 at B = 10006.
  For every B ≤ 10006, p = 10007 satisfies B < p with both 10007 and 10009 prime.
  The leftover is every B > 10006.
-/

namespace OMA.R_OeisA91591_conjecture_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 10006 → ∃ p : ℕ, B < p ∧ p.Prime ∧ (p + 2).Prime

def H2 : Prop :=
  ∀ B : ℕ, 10006 < B → ∃ p : ℕ, B < p ∧ p.Prime ∧ (p + 2).Prime

theorem H1_holds : H1 := by
  intro B hB
  exact ⟨10007, by omega, by norm_num, by norm_num⟩

theorem main : H1 → H2 → OMA.R_OeisA91591_conjecture_R1_H2_R1.H1 := by
  intro h1 h2 B
  rcases Nat.lt_or_ge 10006 B with h | h
  · exact h2 B h
  · exact h1 B h

end OMA.R_OeisA91591_conjecture_R1_H2_R1_H1_R1
