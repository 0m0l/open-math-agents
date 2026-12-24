import OMAReductions.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R1_H1_R1
import Mathlib

open CunninghamChain

/-! Split at the least admissible value. -/

namespace OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop := ∀ L : ℕ, 1 ≤ L → L = 1 → ∃ k : ℕ, 1 ≤ k ∧ ∀ i < L, (6 * k * 2 ^ i - 1).Prime
def H2 : Prop := ∀ L : ℕ, 1 ≤ L → L ≠ 1 → ∃ k : ℕ, 1 ≤ k ∧ ∀ i < L, (6 * k * 2 ^ i - 1).Prime
theorem main : H1 → H2 → OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R1_H1_R1.H2 := by
  intro hA hB L
  intro h1
  by_cases h : L = 1
  · exact hA L h1 h
  · exact hB L h1 h
end OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R1_H1_R1_H2_R1
