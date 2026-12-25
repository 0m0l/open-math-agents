import OMAReductions.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R2
import Mathlib

/-!
  Threshold split for H1 of CunninghamChain.infinitely_many_firstKind_chains.R1.H2.R2 at L = 6.
  For L ≤ 6, p = 89 gives the length-6 first-kind Cunningham chain
  89, 179, 359, 719, 1439, 2879, all prime.
  The leftover is every L > 6.
-/

namespace OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R2_H1_R1

open CunninghamChain

def H1 : Prop :=
  ∀ L : ℕ, L ≤ 6 → ∃ p : ℕ, 2 < p ∧ ∀ i < L, (firstKindTerm p i).Prime

def H2 : Prop :=
  ∀ L : ℕ, 6 < L → ∃ p : ℕ, 2 < p ∧ ∀ i < L, (firstKindTerm p i).Prime

theorem H1_holds : H1 := by
  intro L hL
  refine ⟨89, by norm_num, ?_⟩
  intro i hi
  have hi6 : i < 6 := lt_of_lt_of_le hi hL
  interval_cases i <;> simp only [firstKindTerm] <;> norm_num

theorem main : H1 → H2 → OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R2.H1 := by
  intro h1 h2 L
  rcases Nat.lt_or_ge 6 L with h | h
  · exact h2 L h
  · exact h1 L h

end OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R2_H1_R1
